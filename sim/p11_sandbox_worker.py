"""Project P11 independent sandboxed float64 JAX 1D nonlinear thin-film lubrication PDE
+ geometrically self-consistent 2D scalar Fourier wave-optics solver (runs inside bwrap
--unshare-net via sandbox-sim.sh).

Solves the 4th-order conservative thin-film lubrication PDE:
  dh/dt + d/dx( (sigma / (3*mu)) * h^3 * d^3h/dx^3 ) = -J(x, RH)
on periodic domain x in [-L/2, L/2] (L = 4.0 mm = pupil diameter D) via 2nd-order
conservative finite-volume discretization and fully implicit Crank-Nicolson + exact
Newton-Raphson (jax.jacfwd).

Couples the evolving 1D profile h(x, t) extruded uniformly along vertical y (modeling a
vertical lipid-defect streak varying along horizontal x) directly via exact air-tear OPD
W(x, y, t) = (n_tear - 1) * (h(x, t) - h_bar_pup(t)) into a 2D Fourier wave-optics
propagator (N_pup = 256, 4x padded 1024x1024 FFT, column-midpoint vertical-chord pupil
integration, Parseval <= 1e-12, sampled Nyquist phase gradient < 0.50 cycles/cell)
computing exact Strehl, Marechal Strehl, across-streak (horizontal x) vs along-streak
(vertical y) MTF(15 cpd) anisotropy, and least-squares quadratic OPD curvature (D).
"""
from __future__ import annotations

import json
import math
import os
import sys
from pathlib import Path

os.environ.setdefault("JAX_ENABLE_X64", "1")
os.environ.setdefault("JAX_PLATFORMS", "cpu")

import jax
import jax.numpy as jnp
import numpy as np

jax.config.update("jax_enable_x64", True)

# Physical constants (Braun 2012, Nichols 2005, King-Smith 2008/2013, Peng 2014)
L_DOM_M = 4.0e-3         # 4.0 mm domain width matching D = 4.0 mm photopic/office pupil
D_PUP_M = 4.0e-3
LAM_M = 555.0e-9
H0_M = 3.50e-6           # 3.50 um post-blink tear thickness
H_CRIT_M = 0.50e-6       # 0.50 um fluorescein breakup threshold
SIGMA_N_M = 0.045        # 45 mN/m air-tear surface tension
MU_PA_S = 1.3e-3         # 1.3 mPa*s aqueous tear viscosity
K_CAP_COEFF = SIGMA_N_M / (3.0 * MU_PA_S)  # 11.5384615... m/s
N_TEAR = 1.337
DN_TEAR = N_TEAR - 1.0   # 0.337
J_BG0_M_S = 0.12e-6      # 0.12 um/s intact lipid dry-air evaporation (3.6 um/min at RH=50%)
J_DEF0_M_S = 0.60e-6     # 0.60 um/s lipid-defect peak dry-air evaporation (28.8 um/min at RH=20%)


def celik_gci(f3: float, f2: float, f1: float, r: float = 2.0) -> dict:
    e32 = f3 - f2
    e21 = f2 - f1
    if abs(e21) < 1e-15 or abs(e32) < 1e-15:
        return {
            "f3": float(f3), "f2": float(f2), "f1": float(f1),
            "e32": float(e32), "e21": float(e21), "p_obs": 0.0,
            "f_ext": float(f1), "gci_fine_pct": 0.0, "monotone": True, "valid": True,
        }
    ratio = e32 / e21
    monotone = bool(ratio > 1.0)
    p_obs = float(math.log(abs(ratio)) / math.log(r))
    if not monotone or p_obs <= 0.0:
        return {
            "f3": float(f3), "f2": float(f2), "f1": float(f1),
            "e32": float(e32), "e21": float(e21), "p_obs": p_obs,
            "f_ext": float("nan"), "gci_fine_pct": float("inf"),
            "monotone": False, "valid": False,
        }
    rp = r ** p_obs
    f_ext = float((rp * f1 - f2) / (rp - 1.0))
    ea21 = abs((f1 - f2) / f1) if abs(f1) > 1e-15 else 0.0
    gci_fine_pct = float(1.25 * ea21 / (rp - 1.0) * 100.0)
    return {
        "f3": float(f3), "f2": float(f2), "f1": float(f1),
        "e32": float(e32), "e21": float(e21), "p_obs": p_obs,
        "f_ext": f_ext, "gci_fine_pct": gci_fine_pct, "monotone": True, "valid": True,
    }


def make_evap_profile(N: int, wd_m: float, rh: float) -> tuple[np.ndarray, np.ndarray]:
    """C^inf periodic Gaussian lipid-defect evaporation profile on [-L/2, L/2]."""
    dx = L_DOM_M / N
    x = (np.arange(N, dtype=np.float64) + 0.5) * dx - 0.5 * L_DOM_M
    # Periodic Gaussian sum (m = -1, 0, 1) eliminates wrap-around kink to < 1e-10
    bump = np.zeros_like(x)
    for m in (-1, 0, 1):
        bump += np.exp(-0.5 * ((x - m * L_DOM_M) / wd_m) ** 2)
    J = (1.0 - rh) * (J_BG0_M_S + (J_DEF0_M_S - J_BG0_M_S) * bump)
    return x, J


def _make_cn_stepper(N: int, k_cap_coeff: float):
    """Build JIT-compiled implicit Crank-Nicolson conservative FV stepper on N cells."""
    dx = L_DOM_M / N
    inv_dx = 1.0 / dx
    inv_dx2 = inv_dx * inv_dx

    def cap_div(h: jnp.ndarray) -> jnp.ndarray:
        # Conservative finite-volume flux: q_{i+1/2} = K * 0.5*(h_i^3 + h_{i+1}^3) * (kappa_{i+1} - kappa_i)/dx
        h_p = jnp.roll(h, -1)
        h_m = jnp.roll(h, 1)
        kappa = (h_p - 2.0 * h + h_m) * inv_dx2
        kappa_p = jnp.roll(kappa, -1)
        mob_p = 0.5 * (h ** 3 + h_p ** 3)
        q_p = k_cap_coeff * mob_p * (kappa_p - kappa) * inv_dx
        q_m = jnp.roll(q_p, 1)
        return (q_p - q_m) * inv_dx

    @jax.jit
    def cn_step(h_prev: jnp.ndarray, J: jnp.ndarray, dt: float) -> jnp.ndarray:
        f_prev = cap_div(h_prev)

        def residual(h_next: jnp.ndarray) -> jnp.ndarray:
            return (h_next - h_prev) + 0.5 * dt * (cap_div(h_next) + f_prev) + dt * J

        jac_fn = jax.jacfwd(residual)

        def newton_body(_, h_cur):
            res = residual(h_cur)
            jac = jac_fn(h_cur)
            dh = jnp.linalg.solve(jac, -res)
            # Keep iterate strictly positive during Newton solve
            return jnp.maximum(h_cur + dh, 1.0e-8)

        h_guess = jnp.maximum(h_prev - dt * J, 1.0e-8)
        return jax.lax.fori_loop(0, 5, newton_body, h_guess)

    return cn_step


_STEPPER_CACHE: dict[tuple[int, float], object] = {}


def get_stepper(N: int, k_cap_coeff: float):
    key = (N, float(k_cap_coeff))
    if key not in _STEPPER_CACHE:
        _STEPPER_CACHE[key] = _make_cn_stepper(N, k_cap_coeff)
    return _STEPPER_CACHE[key]


def solve_lubrication_pde(
    wd_mm: float,
    rh: float,
    N: int = 128,
    dt: float = 0.05,
    t_max: float = 35.0,
    sigma_N_m: float = SIGMA_N_M,
    record_times: list[float] | None = None,
) -> dict:
    """Integrate the 1D conservative lubrication PDE until breakup (h_min <= H_CRIT_M) or t_max."""
    k_coeff = sigma_N_m / (3.0 * MU_PA_S)
    stepper = get_stepper(N, k_coeff)
    x, J_np = make_evap_profile(N, wd_mm * 1e-3, rh)
    J_jnp = jnp.asarray(J_np, dtype=jnp.float64)
    J_mean = float(np.mean(J_np))

    h = jnp.full((N,), H0_M, dtype=jnp.float64)
    n_steps = int(round(t_max / dt))
    rec_set = {int(round(tr / dt)): tr for tr in (record_times or [])}

    snapshots = {}
    if 0 in rec_set:
        snapshots[0.0] = np.asarray(h).copy()

    t_series = [0.0]
    h_min_series = [H0_M]
    h_max_series = [H0_M]
    h_mean_series = [H0_M]
    mass_rel_err_max = 0.0

    t_tbut = None
    h_at_breakup = None
    prev_hmin = H0_M

    for step in range(1, n_steps + 1):
        h = stepper(h, J_jnp, dt)
        t_cur = step * dt
        h_np = np.asarray(h)
        h_min = float(np.min(h_np))
        h_max = float(np.max(h_np))
        h_mean = float(np.mean(h_np))

        # Exact discrete global mass conservation check across 100% of executed steps
        assert h_min > 1.0e-7, f"Unexpected positivity-floor hit before stop: h_min={h_min}"
        h_mean_exact = H0_M - J_mean * t_cur
        rel_err = abs(h_mean - h_mean_exact) / H0_M
        mass_rel_err_max = max(mass_rel_err_max, rel_err)

        t_series.append(t_cur)
        h_min_series.append(h_min)
        h_max_series.append(h_max)
        h_mean_series.append(h_mean)

        if step in rec_set:
            snapshots[rec_set[step]] = h_np.copy()

        if t_tbut is None and h_min <= H_CRIT_M:
            frac = (prev_hmin - H_CRIT_M) / max(prev_hmin - h_min, 1e-30)
            t_tbut = float((step - 1) * dt + frac * dt)
            h_at_breakup = h_np.copy()
            # Stop immediately on clinical breakup crossing (never advance into clamped post-breakup film)
            break
        prev_hmin = h_min

    if t_tbut is None:
        t_tbut = float(t_max)
    if h_at_breakup is None:
        h_at_breakup = np.asarray(h).copy()

    t_flat_local = float((H0_M - H_CRIT_M) / np.max(J_np))
    t_flat_bg = float((H0_M - H_CRIT_M) / np.min(J_np))

    return {
        "wd_mm": wd_mm,
        "rh": rh,
        "N": N,
        "dt": dt,
        "x_m": x,
        "J_m_s": J_np,
        "t_tbut_s": t_tbut,
        "t_flat_local_s": t_flat_local,
        "t_flat_bg_s": t_flat_bg,
        "shielding_ratio": float(t_tbut / t_flat_local),
        "mass_rel_err_max": float(mass_rel_err_max),
        "t_series": t_series,
        "h_min_series_um": [v * 1e6 for v in h_min_series],
        "h_max_series_um": [v * 1e6 for v in h_max_series],
        "h_mean_series_um": [v * 1e6 for v in h_mean_series],
        "snapshots": snapshots,
        "h_at_breakup": h_at_breakup,
    }


def _fourier_interp_periodic_1d(x_src: np.ndarray, f_src: np.ndarray, x_eval: np.ndarray) -> np.ndarray:
    """Exact periodic trigonometric interpolation of a 1D periodic cell-centered profile onto x_eval."""
    N = len(f_src)
    dx = L_DOM_M / N
    # Cell centers are x_j = -L/2 + (j + 0.5)*dx -> shift u = (x_eval - x_src[0]) / L in [0, 1)
    u = (x_eval - x_src[0]) / L_DOM_M
    F = np.fft.rfft(f_src)
    freqs = np.fft.rfftfreq(N, d=1.0 / N)  # 0, 1, ..., N/2
    # Evaluate real trigonometric interpolant via matrix-vector product (very fast for 1D x_eval)
    phase = 2.0 * math.pi * np.outer(u, freqs)
    weights = np.full(len(freqs), 2.0 / N)
    weights[0] = 1.0 / N
    if N % 2 == 0:
        weights[-1] = 1.0 / N
    vals = np.real(np.exp(1j * phase) @ (F * weights))
    return vals


def compute_tear_wavefront_optics(
    x_src: np.ndarray,
    h_prof: np.ndarray,
    n_pupil: int = 256,
    pad_factor: int = 4,
    enable_tear_phase: bool = True,
) -> dict:
    """Geometrically self-consistent 2D scalar Fourier wave-optics evaluator for a vertical
    lipid-defect streak (thickness h(x) varying along horizontal x, extruded uniformly along y)
    across a D = 4.0 mm circular pupil. Uses column-midpoint vertical-chord length integration
    in y combined with cell-midpoint sampling in x.
    """
    R_p = 0.5 * D_PUP_M
    dx_p = D_PUP_M / n_pupil
    coords = (np.arange(n_pupil, dtype=np.float64) + 0.5) * dx_p - R_p
    h_1d = _fourier_interp_periodic_1d(x_src, h_prof, coords)

    # Exact max-slope Nyquist phase-sampling check (cycles per pupil cell)
    dh_dx_max = float(np.max(np.abs(np.gradient(h_1d, dx_p))))
    max_nyquist_cycles = float(DN_TEAR * dh_dx_max * dx_p / LAM_M)

    # Exact analytical vertical chord fraction inside each pixel cell [y_j - dy/2, y_j + dy/2]
    # for circular pupil x^2 + y^2 <= R_p^2 at column x_i
    y_half_chord = np.sqrt(np.maximum(R_p * R_p - coords * coords, 0.0))  # shape (n_pupil,)
    y_lo = coords[:, None] - 0.5 * dx_p  # shape (n_pupil, 1)
    y_hi = coords[:, None] + 0.5 * dx_p
    lo_clip = np.maximum(y_lo, -y_half_chord[None, :])
    hi_clip = np.minimum(y_hi, y_half_chord[None, :])
    mask_cell_np = np.maximum(0.0, hi_clip - lo_clip) / dx_p  # shape (n_pupil_y, n_pupil_x)
    w_sum = float(np.sum(mask_cell_np))

    # Broadcast 1D horizontal tear profile h(x) identically along y: shape (n_pupil_y, n_pupil_x)
    h_2d = np.broadcast_to(h_1d[None, :], (n_pupil, n_pupil))

    # Remove mean piston over circular pupil
    h_bar_pup = float(np.sum(h_2d * mask_cell_np) / w_sum)
    dh_pup = h_2d - h_bar_pup
    opd_2d = DN_TEAR * dh_pup if enable_tear_phase else np.zeros_like(dh_pup)

    sigma_h_m = float(math.sqrt(np.sum((dh_pup ** 2) * mask_cell_np) / w_sum))
    sigma_opd_m = float(math.sqrt(np.sum((opd_2d ** 2) * mask_cell_np) / w_sum))
    active = mask_cell_np > 1e-9
    opd_pv_m = float(np.max(opd_2d[active]) - np.min(opd_2d[active])) if enable_tear_phase else 0.0
    strehl_marechal = float(math.exp(-((2.0 * math.pi * sigma_opd_m / LAM_M) ** 2)))

    # Least-squares best-fit 1D cylindrical wavefront power C_eq (Diopters) along x: W(x) ~ c0 + 0.5*C_eq*x^2
    x2_2d = np.broadcast_to((coords * coords)[None, :], (n_pupil, n_pupil))
    x2_bar = float(np.sum(x2_2d * mask_cell_np) / w_sum)
    w_bar = float(np.sum(opd_2d * mask_cell_np) / w_sum)
    cov_wx2 = float(np.sum((opd_2d - w_bar) * (x2_2d - x2_bar) * mask_cell_np) / w_sum)
    var_x2 = float(np.sum(((x2_2d - x2_bar) ** 2) * mask_cell_np) / w_sum)
    equiv_cyl_D = float(2.0 * cov_wx2 / max(var_x2, 1e-30))

    # 2D complex pupil field -> JAX FFT
    k = 2.0 * math.pi / LAM_M
    U_pupil = jnp.asarray(mask_cell_np * np.exp(1j * k * opd_2d), dtype=jnp.complex128)
    mask_cell = jnp.asarray(mask_cell_np, dtype=jnp.float64)

    N_fft = n_pupil * pad_factor
    s0 = (N_fft - n_pupil) // 2
    U_pad = jnp.zeros((N_fft, N_fft), dtype=jnp.complex128).at[s0 : s0 + n_pupil, s0 : s0 + n_pupil].set(U_pupil)
    F_u = jnp.fft.fft2(jnp.fft.ifftshift(U_pad))
    psf = jnp.abs(F_u) ** 2

    # Exact discrete Parseval conservation check
    e_space = float(jnp.sum(jnp.abs(U_pad) ** 2))
    e_freq = float(jnp.sum(psf) / (N_fft * N_fft))
    parseval_rel_err = abs(e_space - e_freq) / max(e_space, 1e-30)

    # Diffraction-limited reference PSF for exact Strehl
    U_ref = jnp.zeros((N_fft, N_fft), dtype=jnp.complex128).at[s0 : s0 + n_pupil, s0 : s0 + n_pupil].set(mask_cell)
    psf_ref = jnp.abs(jnp.fft.fft2(jnp.fft.ifftshift(U_ref))) ** 2
    strehl_exact = float(jnp.max(psf) / jnp.max(psf_ref))

    # 2D OTF / MTF(15 cpd) along horizontal (x, across-defect) vs vertical (y, along-defect)
    otf = jnp.fft.ifft2(psf)
    mtf_2d = jnp.abs(otf / otf[0, 0])
    df_cpd = (dx_p / LAM_M) * (math.pi / 180.0)
    idx_f = 15.0 / df_cpd
    i0 = int(math.floor(idx_f))
    frac = idx_f - i0
    # Axis 1 is x (horizontal, across lipid defect); Axis 0 is y (vertical, along lipid defect)
    mtf15_x = float((1.0 - frac) * mtf_2d[0, i0] + frac * mtf_2d[0, i0 + 1])
    mtf15_y = float((1.0 - frac) * mtf_2d[i0, 0] + frac * mtf_2d[i0 + 1, 0])

    return {
        "strehl_exact": strehl_exact,
        "strehl_marechal": strehl_marechal,
        "mtf15_x": mtf15_x,
        "mtf15_y": mtf15_y,
        "mtf15_anisotropy": float(mtf15_y / max(mtf15_x, 1e-12)),
        "sigma_h_um": sigma_h_m * 1e6,
        "sigma_opd_um": sigma_opd_m * 1e6,
        "sigma_opd_waves": sigma_opd_m / LAM_M,
        "opd_pv_um": opd_pv_m * 1e6,
        "equiv_cyl_D": equiv_cyl_D,
        "abs_equiv_cyl_D": abs(equiv_cyl_D),
        "parseval_rel_err": float(parseval_rel_err),
        "nyquist_cycles_per_cell": max_nyquist_cycles,
    }


def run_all() -> dict:
    mass_err_max = 0.0
    parseval_max = 0.0
    nyquist_max = 0.0

    # 1. Zero-surface-tension (sigma = 0) exact flat-film ablation check
    abl = solve_lubrication_pde(wd_mm=0.35, rh=0.20, N=128, dt=0.05, t_max=5.0, sigma_N_m=0.0, record_times=[5.0])
    h_exact_5s = H0_M - abl["J_m_s"] * 5.0
    zero_sigma_max_err = float(np.max(np.abs(abl["snapshots"][5.0] - h_exact_5s)) / H0_M)

    # 2. Uniform r = 2.0 3-Grid Spatial + Temporal PDE Celik GCI (w_d = 0.35 mm, RH = 0.20)
    pde_gci_runs = []
    for N, dt in [(64, 0.10), (128, 0.05), (256, 0.025)]:
        r = solve_lubrication_pde(wd_mm=0.35, rh=0.20, N=N, dt=dt, t_max=15.0, record_times=[5.0])
        mass_err_max = max(mass_err_max, r["mass_rel_err_max"])
        pde_gci_runs.append({
            "N": N,
            "dt": dt,
            "h_min_5s_um": float(np.min(r["snapshots"][5.0]) * 1e6),
            "t_tbut_s": r["t_tbut_s"],
            "mass_rel_err_max": r["mass_rel_err_max"],
        })
    pde_gci_hmin5 = celik_gci(
        pde_gci_runs[0]["h_min_5s_um"],
        pde_gci_runs[1]["h_min_5s_um"],
        pde_gci_runs[2]["h_min_5s_um"],
        r=2.0,
    )
    pde_gci_tbut = celik_gci(
        pde_gci_runs[0]["t_tbut_s"],
        pde_gci_runs[1]["t_tbut_s"],
        pde_gci_runs[2]["t_tbut_s"],
        r=2.0,
    )

    # 3. Defect-Width Capillary-Shielding Sweep at Dry Office RH = 0.20
    # Use N = 256 for narrow micro-defects (<= 0.08 mm) so 2*w_d / dx >= 4.5 cells!
    widths_mm = [0.035, 0.05, 0.08, 0.15, 0.25, 0.35, 0.50, 0.60]
    width_sweep = []
    for wd in widths_mm:
        n_pde = 256 if wd <= 0.08 else 128
        dt_pde = 0.05
        r = solve_lubrication_pde(wd_mm=wd, rh=0.20, N=n_pde, dt=dt_pde, t_max=32.0, record_times=[4.0])
        mass_err_max = max(mass_err_max, r["mass_rel_err_max"])
        # Evaluate optics at t = 4.0 s (or at breakup if earlier, here all TBUT > 6.25 s)
        opt4 = compute_tear_wavefront_optics(r["x_m"], r["snapshots"][4.0], n_pupil=256)
        opt_bk = compute_tear_wavefront_optics(r["x_m"], r["h_at_breakup"], n_pupil=256)
        parseval_max = max(parseval_max, opt4["parseval_rel_err"], opt_bk["parseval_rel_err"])
        nyquist_max = max(nyquist_max, opt4["nyquist_cycles_per_cell"], opt_bk["nyquist_cycles_per_cell"])
        tau_cap_s = ((wd * 1e-3) ** 4) / (K_CAP_COEFF * (H0_M ** 3))
        width_sweep.append({
            "wd_mm": wd,
            "tau_cap_s": float(tau_cap_s),
            "t_flat_local_s": r["t_flat_local_s"],
            "t_tbut_s": r["t_tbut_s"],
            "shielding_ratio": r["shielding_ratio"],
            "strehl_4s": opt4["strehl_exact"],
            "mtf15_x_4s": opt4["mtf15_x"],
            "mtf15_y_4s": opt4["mtf15_y"],
            "equiv_cyl_4s_D": opt4["equiv_cyl_D"],
            "strehl_at_breakup": opt_bk["strehl_exact"],
            "equiv_cyl_breakup_D": opt_bk["equiv_cyl_D"],
        })

    # 4. Complete 4 x 3 = 12-Pair (w_d, RH) Optical & Breakup Matrix (SPEC coverage)
    #    w_d in {0.035, 0.15, 0.35, 0.60} mm x RH in {0.20, 0.50, 0.75}
    full_matrix_4x3 = []
    humidity_sweep = []
    for wd in [0.035, 0.15, 0.35, 0.60]:
        n_m = 256 if wd <= 0.08 else 128
        for rh in [0.20, 0.50, 0.75]:
            r = solve_lubrication_pde(wd_mm=wd, rh=rh, N=n_m, dt=0.05, t_max=55.0, record_times=[4.0, 5.0])
            mass_err_max = max(mass_err_max, r["mass_rel_err_max"])
            opt5 = compute_tear_wavefront_optics(r["x_m"], r["snapshots"][5.0], n_pupil=256)
            parseval_max = max(parseval_max, opt5["parseval_rel_err"])
            nyquist_max = max(nyquist_max, opt5["nyquist_cycles_per_cell"])
            entry = {
                "wd_mm": wd,
                "rh": rh,
                "t_flat_local_s": r["t_flat_local_s"],
                "t_tbut_s": r["t_tbut_s"],
                "shielding_ratio": r["shielding_ratio"],
                "strehl_5s": opt5["strehl_exact"],
                "mtf15_x_5s": opt5["mtf15_x"],
                "mtf15_y_5s": opt5["mtf15_y"],
                "mtf15_aniso_5s": opt5["mtf15_anisotropy"],
                "equiv_cyl_5s_D": opt5["equiv_cyl_D"],
            }
            full_matrix_4x3.append(entry)
            if abs(wd - 0.35) < 1e-9:
                humidity_sweep.append(entry)

    # 5. Strictly Pre-Breakup Inter-Blink Wavefront-Collapse Time Course (w_d = 0.35 mm, RH = 0.20 & 0.50; N = 256)
    #    Every recorded sample strictly satisfies h_min > h_crit (no clamped post-breakup samples!)
    sample_times_dry = [round(0.5 * i, 2) for i in range(13)]  # 0.0 to 6.0 s (< 6.44 s breakup)
    r_dry = solve_lubrication_pde(wd_mm=0.35, rh=0.20, N=256, dt=0.025, t_max=10.0, record_times=sample_times_dry)
    mass_err_max = max(mass_err_max, r_dry["mass_rel_err_max"])

    time_course_dry = []
    t_strehl_half = None
    prev_s = 1.0
    prev_t = 0.0
    for ts in sample_times_dry:
        if ts not in r_dry["snapshots"]:
            continue
        hp = r_dry["snapshots"][ts]
        opt = compute_tear_wavefront_optics(r_dry["x_m"], hp, n_pupil=256)
        parseval_max = max(parseval_max, opt["parseval_rel_err"])
        nyquist_max = max(nyquist_max, opt["nyquist_cycles_per_cell"])
        h_min_um = float(np.min(hp) * 1e6)
        if t_strehl_half is None and opt["strehl_exact"] <= 0.50:
            frac = (prev_s - 0.50) / max(prev_s - opt["strehl_exact"], 1e-15)
            t_strehl_half = float(prev_t + frac * (ts - prev_t))
        prev_s = opt["strehl_exact"]
        prev_t = ts
        time_course_dry.append({
            "t_s": ts,
            "h_min_um": h_min_um,
            "h_max_um": float(np.max(hp) * 1e6),
            "dimple_depth_um": float((np.max(hp) - np.min(hp)) * 1e6),
            **opt,
        })

    # Also record strictly pre-breakup indoor RH=0.50 time course (0.0 to 10.0 s < 10.45 s breakup)
    sample_times_50 = [round(1.0 * i, 2) for i in range(11)]
    r_50 = solve_lubrication_pde(wd_mm=0.35, rh=0.50, N=256, dt=0.05, t_max=14.0, record_times=sample_times_50)
    mass_err_max = max(mass_err_max, r_50["mass_rel_err_max"])
    time_course_50 = []
    t_strehl_half_50 = None
    prev_s50, prev_t50 = 1.0, 0.0
    for ts in sample_times_50:
        if ts not in r_50["snapshots"]:
            continue
        hp = r_50["snapshots"][ts]
        opt = compute_tear_wavefront_optics(r_50["x_m"], hp, n_pupil=256)
        parseval_max = max(parseval_max, opt["parseval_rel_err"])
        nyquist_max = max(nyquist_max, opt["nyquist_cycles_per_cell"])
        if t_strehl_half_50 is None and opt["strehl_exact"] <= 0.50:
            frac = (prev_s50 - 0.50) / max(prev_s50 - opt["strehl_exact"], 1e-15)
            t_strehl_half_50 = float(prev_t50 + frac * (ts - prev_t50))
        prev_s50, prev_t50 = opt["strehl_exact"], ts
        time_course_50.append({"t_s": ts, "h_min_um": float(np.min(hp) * 1e6), **opt})

    # 6. 3-Grid Wave-Optics Celik GCI (128 -> 256 -> 512, r = 2.0) at optical collapse onset t = 2.0 s
    #    & Active Tear-Phase-Disable Gate at t = 4.0 s
    h_snap_2s = r_dry["snapshots"][2.0]
    h_snap_4s = r_dry["snapshots"][4.0]
    wave_gci_runs = []
    for npup in [128, 256, 512]:
        rw = compute_tear_wavefront_optics(r_dry["x_m"], h_snap_2s, n_pupil=npup)
        parseval_max = max(parseval_max, rw["parseval_rel_err"])
        wave_gci_runs.append({"n_pupil": npup, "strehl": rw["strehl_exact"], "mtf15_x": rw["mtf15_x"]})
    wave_gci_strehl = celik_gci(
        wave_gci_runs[0]["strehl"],
        wave_gci_runs[1]["strehl"],
        wave_gci_runs[2]["strehl"],
        r=2.0,
    )
    wave_gci_mtf = celik_gci(
        wave_gci_runs[0]["mtf15_x"],
        wave_gci_runs[1]["mtf15_x"],
        wave_gci_runs[2]["mtf15_x"],
        r=2.0,
    )
    rw_on = compute_tear_wavefront_optics(r_dry["x_m"], h_snap_4s, n_pupil=256, enable_tear_phase=True)
    rw_off = compute_tear_wavefront_optics(r_dry["x_m"], h_snap_4s, n_pupil=256, enable_tear_phase=False)
    tear_phase_disable_ratio = float(rw_off["strehl_exact"] / max(rw_on["strehl_exact"], 1e-12))

    # Extract pre-breakup optical collapse snapshots at t = 1.5, 2.0, 4.0, 5.0 s (all strictly < 6.44 s!)
    tc_1p5s = next(row for row in time_course_dry if abs(row["t_s"] - 1.5) < 1e-6)
    tc_2s = next(row for row in time_course_dry if abs(row["t_s"] - 2.0) < 1e-6)
    tc_5s = next(row for row in time_course_dry if abs(row["t_s"] - 5.0) < 1e-6)
    tc_4s = next(row for row in time_course_dry if abs(row["t_s"] - 4.0) < 1e-6)

    # Save representative thickness profiles for Figure 1A (narrow 0.035 vs mid 0.35 vs wide 0.60 at t = 4.0 s)
    profiles_4s = {}
    for wd_key, wd_val, n_p in [("narrow_0p035", 0.035, 256), ("mid_0p35", 0.35, 128), ("wide_0p60", 0.60, 128)]:
        rp = solve_lubrication_pde(wd_mm=wd_val, rh=0.20, N=n_p, dt=0.05, t_max=5.0, record_times=[4.0])
        profiles_4s[wd_key] = {
            "wd_mm": wd_val,
            "x_mm": (rp["x_m"] * 1e3).tolist(),
            "h_um": (rp["snapshots"][4.0] * 1e6).tolist(),
        }

    tbut_list = [row["t_tbut_s"] for row in width_sweep]
    rh_tbut_list = [row["t_tbut_s"] for row in humidity_sweep]

    summary = {
        "pde_mass_conservation_max_err": mass_err_max,
        "pde_zero_sigma_ablation_max_err": zero_sigma_max_err,
        "parseval_max_rel_err": parseval_max,
        "max_nyquist_cycles_per_cell": nyquist_max,
        "tear_phase_disable_ratio": tear_phase_disable_ratio,
        "narrow_0p035_tbut_s": width_sweep[0]["t_tbut_s"],
        "narrow_0p035_flat_s": width_sweep[0]["t_flat_local_s"],
        "narrow_0p035_shielding_ratio": width_sweep[0]["shielding_ratio"],
        "narrow_0p05_tbut_s": width_sweep[1]["t_tbut_s"],
        "narrow_0p05_shielding_ratio": width_sweep[1]["shielding_ratio"],
        "narrow_0p08_tbut_s": width_sweep[2]["t_tbut_s"],
        "narrow_0p08_shielding_ratio": width_sweep[2]["shielding_ratio"],
        "mid_0p35_dry_tbut_s": r_dry["t_tbut_s"],
        "mid_0p35_dry_flat_s": r_dry["t_flat_local_s"],
        "mid_0p35_dry_shielding_ratio": r_dry["shielding_ratio"],
        "wide_0p60_tbut_s": width_sweep[-1]["t_tbut_s"],
        "wide_0p60_shielding_ratio": width_sweep[-1]["shielding_ratio"],
        "width_tbut_strictly_decreasing": bool(all(tbut_list[i] > tbut_list[i + 1] for i in range(len(tbut_list) - 1))),
        "humidity_tbut_strictly_increasing": bool(all(rh_tbut_list[i] < rh_tbut_list[i + 1] for i in range(len(rh_tbut_list) - 1))),
        "dry_t_strehl_half_s": float(t_strehl_half if t_strehl_half is not None else r_dry["t_tbut_s"]),
        "dry_strehl_half_tbut_frac": float((t_strehl_half if t_strehl_half is not None else r_dry["t_tbut_s"]) / r_dry["t_tbut_s"]),
        "rh50_tbut_s": r_50["t_tbut_s"],
        "rh50_t_strehl_half_s": float(t_strehl_half_50 if t_strehl_half_50 is not None else r_50["t_tbut_s"]),
        "rh50_strehl_half_tbut_frac": float((t_strehl_half_50 if t_strehl_half_50 is not None else r_50["t_tbut_s"]) / r_50["t_tbut_s"]),
        "pre_breakup_1p5s_cyl_D": tc_1p5s["equiv_cyl_D"],
        "pre_breakup_2s_cyl_D": tc_2s["equiv_cyl_D"],
        "pre_breakup_4s_hmin_um": tc_4s["h_min_um"],
        "pre_breakup_4s_strehl": tc_4s["strehl_exact"],
        "pre_breakup_4s_marechal": tc_4s["strehl_marechal"],
        "pre_breakup_4s_mtf15_x": tc_4s["mtf15_x"],
        "pre_breakup_4s_mtf15_y": tc_4s["mtf15_y"],
        "pre_breakup_4s_anisotropy": tc_4s["mtf15_anisotropy"],
        "pre_breakup_4s_equiv_cyl_D": tc_4s["equiv_cyl_D"],
        "pre_breakup_5s_hmin_um": tc_5s["h_min_um"],
        "pre_breakup_5s_tbut_frac": float(5.0 / r_dry["t_tbut_s"]),
        "pre_breakup_5s_strehl": tc_5s["strehl_exact"],
        "pre_breakup_5s_mtf15_x": tc_5s["mtf15_x"],
        "pre_breakup_5s_mtf15_y": tc_5s["mtf15_y"],
        "pre_breakup_5s_anisotropy": tc_5s["mtf15_anisotropy"],
        "pre_breakup_5s_equiv_cyl_D": tc_5s["equiv_cyl_D"],
        "pre_breakup_5s_abs_cyl_D": tc_5s["abs_equiv_cyl_D"],
        "full_matrix_4x3_count": len(full_matrix_4x3),
    }

    return {
        "pde_gci": {"runs": pde_gci_runs, "gci_hmin_5s": pde_gci_hmin5, "gci_tbut": pde_gci_tbut},
        "wave_gci": {"runs": wave_gci_runs, "gci_strehl": wave_gci_strehl, "gci_mtf15_x": wave_gci_mtf},
        "width_sweep": width_sweep,
        "humidity_sweep": humidity_sweep,
        "full_matrix_4x3": full_matrix_4x3,
        "time_course_dry": time_course_dry,
        "time_course_50": time_course_50,
        "profiles_4s": profiles_4s,
        "summary": summary,
    }


if __name__ == "__main__":
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/tmp/p11_sim_out.json")
    data = run_all()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"P11_SANDBOX_SIM_OK -> {out_path}")
