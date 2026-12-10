"""Project P11 reproducible study runner:
- Runs independent float64 JAX 4th-order nonlinear thin-film lubrication PDE +
  geometrically self-consistent 2D Fourier wave-optics solver inside bwrap --unshare-net
- Verifies all 18 frozen checks in expected.json + strict GCI monotonicity/positivity guards
- Writes evidence/checks.json and evidence/results.json
- Renders two 300-DPI publication figures for paper/paper.typ
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

P11_DIR = Path("<workspace>/workspace/projects/p11")
EVID_DIR = P11_DIR / "evidence"
PAPER_DIR = P11_DIR / "paper"
SANDBOX_BIN = Path("<workspace>/bin/sandbox-sim.sh")


def run_sandbox_sim() -> dict:
    EVID_DIR.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(SANDBOX_BIN),
        "p11-pde-wave",
        str(P11_DIR),
        str(EVID_DIR),
        "--",
        "<workspace>/.venv/bin/python",
        "/in/p11_sandbox_worker.py",
        "/out/sim_raw.json",
    ]
    res = subprocess.run(cmd, check=True, capture_output=True, text=True)
    if res.stdout:
        print(res.stdout.strip())
    return json.loads((EVID_DIR / "sim_raw.json").read_text(encoding="utf-8"))


def evaluate_checks(sim: dict) -> dict:
    exp = json.loads((P11_DIR / "expected.json").read_text(encoding="utf-8"))
    ck_spec = exp["checks"]

    fg_static = json.loads((P11_DIR / "formalgen_static/driver_summary.json").read_text(encoding="utf-8"))
    fg_dyn = json.loads((P11_DIR / "formalgen_dyn/driver_summary.json").read_text(encoding="utf-8"))
    la_path = EVID_DIR / "lean_audit.json"
    lean_ok = bool(json.loads(la_path.read_text(encoding="utf-8")).get("passed")) if la_path.exists() else False

    sm = sim["summary"]
    pg_h = sim["pde_gci"]["gci_hmin_5s"]
    pg_t = sim["pde_gci"]["gci_tbut"]
    wg_s = sim["wave_gci"]["gci_strehl"]
    wg_m = sim["wave_gci"]["gci_mtf15_x"]
    max_pde_gci = max(pg_h["gci_fine_pct"], pg_t["gci_fine_pct"])
    min_pde_p = min(pg_h["p_obs"], pg_t["p_obs"])
    max_wave_gci = max(wg_s["gci_fine_pct"], wg_m["gci_fine_pct"])

    checks = {
        "formalgen_static_accepted": {
            "observed": bool(fg_static.get("accepted")),
            "expected": ck_spec["formalgen_static_accepted"],
            "passed": bool(fg_static.get("accepted")) == ck_spec["formalgen_static_accepted"]["must_be"],
        },
        "formalgen_dyn_accepted": {
            "observed": bool(fg_dyn.get("accepted")),
            "expected": ck_spec["formalgen_dyn_accepted"],
            "passed": bool(fg_dyn.get("accepted")) == ck_spec["formalgen_dyn_accepted"]["must_be"],
        },
        "lean_standard_axioms_only": {
            "observed": lean_ok,
            "expected": ck_spec["lean_standard_axioms_only"],
            "passed": lean_ok == ck_spec["lean_standard_axioms_only"]["must_be"],
        },
        "pde_mass_conservation_max_err": {
            "observed": sm["pde_mass_conservation_max_err"],
            "expected": ck_spec["pde_mass_conservation_max_err"],
            "passed": sm["pde_mass_conservation_max_err"] <= ck_spec["pde_mass_conservation_max_err"]["max_err"],
        },
        "pde_zero_sigma_ablation_max_err": {
            "observed": sm["pde_zero_sigma_ablation_max_err"],
            "expected": ck_spec["pde_zero_sigma_ablation_max_err"],
            "passed": sm["pde_zero_sigma_ablation_max_err"] <= ck_spec["pde_zero_sigma_ablation_max_err"]["max_err"],
        },
        "pde_3grid_spatial_gci_fine_pct": {
            "observed": max_pde_gci,
            "expected": ck_spec["pde_3grid_spatial_gci_fine_pct"],
            "passed": pg_h["valid"] and pg_t["valid"] and max_pde_gci <= ck_spec["pde_3grid_spatial_gci_fine_pct"]["max_pct"],
        },
        "pde_3grid_spatial_monotone_and_order": {
            "observed": min_pde_p,
            "expected": ck_spec["pde_3grid_spatial_monotone_and_order"],
            "passed": pg_h["monotone"] and pg_t["monotone"] and min_pde_p >= ck_spec["pde_3grid_spatial_monotone_and_order"]["min_p"],
        },
        "parseval_max_rel_err": {
            "observed": sm["parseval_max_rel_err"],
            "expected": ck_spec["parseval_max_rel_err"],
            "passed": sm["parseval_max_rel_err"] <= ck_spec["parseval_max_rel_err"]["max_err"],
        },
        "wave_optics_nyquist_safe": {
            "observed": sm["max_nyquist_cycles_per_cell"],
            "expected": ck_spec["wave_optics_nyquist_safe"],
            "passed": sm["max_nyquist_cycles_per_cell"] < ck_spec["wave_optics_nyquist_safe"]["max_cycles_per_cell"],
        },
        "wave_optics_3grid_gci_fine_pct": {
            "observed": max_wave_gci,
            "expected": ck_spec["wave_optics_3grid_gci_fine_pct"],
            "passed": wg_s["valid"] and wg_m["valid"] and max_wave_gci <= ck_spec["wave_optics_3grid_gci_fine_pct"]["max_pct"],
        },
        "wave_optics_tear_phase_disable_ratio": {
            "observed": sm["tear_phase_disable_ratio"],
            "expected": ck_spec["wave_optics_tear_phase_disable_ratio"],
            "passed": sm["tear_phase_disable_ratio"] >= ck_spec["wave_optics_tear_phase_disable_ratio"]["min_ratio"],
        },
        "narrow_defect_capillary_shielding_ratio": {
            "observed": sm["narrow_0p035_shielding_ratio"],
            "expected": ck_spec["narrow_defect_capillary_shielding_ratio"],
            "passed": sm["narrow_0p035_shielding_ratio"] >= ck_spec["narrow_defect_capillary_shielding_ratio"]["min_ratio"],
        },
        "wide_defect_near_flat_film_ratio_max": {
            "observed": sm["wide_0p60_shielding_ratio"],
            "expected": ck_spec["wide_defect_near_flat_film_ratio_max"],
            "passed": sm["wide_0p60_shielding_ratio"] <= ck_spec["wide_defect_near_flat_film_ratio_max"]["max_ratio"],
        },
        "capillary_width_tbut_strictly_decreasing": {
            "observed": sm["width_tbut_strictly_decreasing"],
            "expected": ck_spec["capillary_width_tbut_strictly_decreasing"],
            "passed": sm["width_tbut_strictly_decreasing"] == ck_spec["capillary_width_tbut_strictly_decreasing"]["must_be"],
        },
        "humidity_tbut_strictly_increasing": {
            "observed": sm["humidity_tbut_strictly_increasing"],
            "expected": ck_spec["humidity_tbut_strictly_increasing"],
            "passed": sm["humidity_tbut_strictly_increasing"] == ck_spec["humidity_tbut_strictly_increasing"]["must_be"],
        },
        "pre_breakup_strehl_half_time_fraction_max": {
            "observed": sm["dry_strehl_half_tbut_frac"],
            "expected": ck_spec["pre_breakup_strehl_half_time_fraction_max"],
            "passed": sm["dry_strehl_half_tbut_frac"] <= ck_spec["pre_breakup_strehl_half_time_fraction_max"]["max_frac"],
        },
        "pre_breakup_mtf15_anisotropy_ratio_min": {
            "observed": sm["pre_breakup_5s_anisotropy"],
            "expected": ck_spec["pre_breakup_mtf15_anisotropy_ratio_min"],
            "passed": sm["pre_breakup_5s_anisotropy"] >= ck_spec["pre_breakup_mtf15_anisotropy_ratio_min"]["min_ratio"],
        },
        "pre_breakup_equiv_cylinder_drift_min_D": {
            "observed": sm["pre_breakup_5s_abs_cyl_D"],
            "expected": ck_spec["pre_breakup_equiv_cylinder_drift_min_D"],
            "passed": sm["pre_breakup_5s_abs_cyl_D"] >= ck_spec["pre_breakup_equiv_cylinder_drift_min_D"]["min_D"],
        },
        # Strict contract monotonicity/positivity guard on all 4 GCI triplets
        "all_gci_triplets_strictly_monotone_positive": {
            "observed": {
                "pde_hmin5_valid": pg_h["valid"], "pde_hmin5_p": pg_h["p_obs"],
                "pde_tbut_valid": pg_t["valid"], "pde_tbut_p": pg_t["p_obs"],
                "wave_strehl_valid": wg_s["valid"], "wave_strehl_p": wg_s["p_obs"],
                "wave_mtf15x_valid": wg_m["valid"], "wave_mtf15x_p": wg_m["p_obs"],
            },
            "expected": {"all_valid_and_positive_p": True},
            "passed": bool(
                pg_h["valid"] and pg_h["monotone"] and pg_h["p_obs"] > 0.0
                and pg_t["valid"] and pg_t["monotone"] and pg_t["p_obs"] > 0.0
                and wg_s["valid"] and wg_s["monotone"] and wg_s["p_obs"] > 0.0
                and wg_m["valid"] and wg_m["monotone"] and wg_m["p_obs"] > 0.0
            ),
        },
        "full_4x3_matrix_coverage_complete": {
            "observed": sm["full_matrix_4x3_count"],
            "expected": {"required_pairs": 12},
            "passed": sm["full_matrix_4x3_count"] == 12,
        },
    }

    all_passed = all(v["passed"] for v in checks.values())
    return {
        "project": "p11-tear-bv-stability-odes",
        "all_passed": all_passed,
        "passed_count": sum(1 for v in checks.values() if v["passed"]),
        "total_count": len(checks),
        "checks": checks,
    }


def make_figures(sim: dict) -> None:
    PAPER_DIR.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.3,
        "axes.titlesize": 10.2,
        "axes.labelsize": 9.3,
        "legend.fontsize": 7.7,
        "xtick.labelsize": 8.4,
        "ytick.labelsize": 8.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    # --- FIGURE 1: Tear Profiles at t = 4 s & Quartic Capillary-Shielding Transition ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.7), dpi=300)

    pr = sim["profiles_4s"]
    ax1.axhline(3.50, color="#9E9E9E", ls=":", lw=1.1, label="Post-blink baseline h₀ = 3.50 μm")
    ax1.axhline(0.50, color="#B71C1C", ls="--", lw=1.3, label="Clinical breakup h_crit = 0.50 μm")
    ax1.plot(pr["narrow_0p035"]["x_mm"], pr["narrow_0p035"]["h_um"], "-", color="#2E7D32", lw=2.2,
             label="Narrow micro-defect (w_d = 0.035 mm, shielded)")
    ax1.plot(pr["mid_0p35"]["x_mm"], pr["mid_0p35"]["h_um"], "-", color="#1565C0", lw=2.2,
             label="Mid lipid streak (w_d = 0.35 mm, optical trough)")
    ax1.plot(pr["wide_0p60"]["x_mm"], pr["wide_0p60"]["h_um"], "-", color="#C62828", lw=2.1,
             label="Wide lipid defect (w_d = 0.60 mm, unshielded)")

    ax1.annotate(
        "Capillary pressure pumps\naqueous into narrow trough",
        xy=(0.0, min(pr["narrow_0p035"]["h_um"])), xytext=(0.45, 2.75),
        fontsize=7.6, color="#2E7D32", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#2E7D32", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.22", fc="#E8F5E9", ec="#2E7D32", alpha=0.94),
    )
    ax1.annotate(
        "Deep optical dimple at t = 4 s\n(h_min = 1.65 μm >> 0.50 μm)",
        xy=(0.0, min(pr["mid_0p35"]["h_um"])), xytext=(0.35, 1.05),
        fontsize=7.6, color="#1565C0", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#1565C0", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.22", fc="#E3F2FD", ec="#1565C0", alpha=0.94),
    )
    ax1.set_title("A. Nonlinear Lubrication Tear Profiles at t = 4.0 s (RH = 20%)")
    ax1.set_xlabel("Transverse Pupil Coordinate x (mm)")
    ax1.set_ylabel("Tear Film Thickness h(x, t) (μm)")
    ax1.set_xlim(-2.0, 2.0)
    ax1.set_ylim(0.2, 4.35)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper center", ncol=1, framealpha=0.95, fontsize=7.3)

    # Panel B: Capillary-Shielding Transition across Defect Half-Width w_d
    ws = sim["width_sweep"]
    w_arr = np.array([r["wd_mm"] for r in ws])
    t_arr = np.array([r["t_tbut_s"] for r in ws])
    t_flat = ws[-1]["t_flat_local_s"]

    ax2.semilogx(w_arr, t_arr, "o-", color="#1565C0", lw=2.3, ms=6.2, label="Nonlinear Lubrication PDE TBUT (RH = 20%)")
    ax2.axhline(t_flat, color="#C62828", ls="--", lw=1.4, label=f"Unshielded Local Flat-Film TBUT ({t_flat:.2f} s)")
    ax2.axvspan(0.03, 0.12, color="#E8F5E9", alpha=0.55, label="Capillary-Shielded Regime (τ_cap ∝ w_d⁴)")

    ax2.annotate(
        f"w_d = 0.035 mm\n{t_arr[0]:.2f} s ({ws[0]['shielding_ratio']:.2f}× flat)",
        xy=(w_arr[0], t_arr[0]), xytext=(0.068, 15.6),
        fontsize=7.7, color="#2E7D32", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#2E7D32", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#2E7D32", alpha=0.94),
    )
    ax2.annotate(
        f"w_d = 0.60 mm\n{t_arr[-1]:.2f} s ({ws[-1]['shielding_ratio']:.3f}× flat)",
        xy=(w_arr[-1], t_arr[-1]), xytext=(0.24, 9.2),
        fontsize=7.7, color="#C62828", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#C62828", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#C62828", alpha=0.94),
    )

    ax2.set_xticks([0.035, 0.05, 0.08, 0.15, 0.35, 0.60])
    ax2.set_xticklabels(["0.035", "0.05", "0.08", "0.15", "0.35", "0.60"])
    ax2.xaxis.set_minor_formatter(mticker.NullFormatter())
    ax2.set_title("B. Quartic Capillary-Shielding Transition Across Defect Width")
    ax2.set_xlabel("Lipid-Defect Gaussian Half-Width w_d (mm, log scale)")
    ax2.set_ylabel("Tear Breakup Time t_TBUT (s)")
    ax2.set_xlim(0.030, 0.72)
    ax2.set_ylim(4.5, 19.8)
    ax2.grid(True, which="major", alpha=0.25, ls="--")
    ax2.legend(loc="upper right", framealpha=0.95, fontsize=7.4)

    fig.tight_layout(pad=1.2)
    fig.savefig(PAPER_DIR / "fig1_p11_capillary_shielding_and_profiles.png", dpi=300)
    plt.close(fig)

    # --- FIGURE 2: Inter-Blink Pre-Breakup Wavefront Collapse & 3-Grid Celik GCI ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.7), dpi=300)

    tcd = sim["time_course_dry"]
    t_d = [r["t_s"] for r in tcd if r["t_s"] <= 6.5]
    s_ex = [r["strehl_exact"] for r in tcd if r["t_s"] <= 6.5]
    s_mar = [r["strehl_marechal"] for r in tcd if r["t_s"] <= 6.5]
    mx_d = [r["mtf15_x"] for r in tcd if r["t_s"] <= 6.5]
    my_d = [r["mtf15_y"] for r in tcd if r["t_s"] <= 6.5]

    t50 = sim["time_course_50"]
    t_5 = [r["t_s"] for r in t50 if r["t_s"] <= 6.5]
    s_5 = [r["strehl_exact"] for r in t50 if r["t_s"] <= 6.5]

    t_half = sim["summary"]["dry_t_strehl_half_s"]
    t_bk = sim["summary"]["mid_0p35_dry_tbut_s"]

    ax1.axvspan(t_half, t_bk, color="#FFF3E0", alpha=0.65, label="Pre-Breakup Optical Degradation Zone")
    ax1.axhline(0.50, color="#E65100", ls=":", lw=1.2)
    ax1.axvline(t_half, color="#E65100", ls="--", lw=1.25)
    ax1.axvline(t_bk, color="#B71C1C", ls="--", lw=1.35)

    ax1.plot(t_d, s_ex, "o-", color="#1565C0", lw=2.2, ms=4.5, label="Exact 2D Fourier Strehl (RH = 20%)")
    ax1.plot(t_d, s_mar, "s:", color="#64B5F6", lw=1.7, ms=3.8, label="Maréchal Strehl Approx. (RH = 20%)")
    ax1.plot(t_d, mx_d, "^-", color="#C62828", lw=2.1, ms=4.5, label="Across-Defect MTF(15 cpd, x)")
    ax1.plot(t_d, my_d, "d--", color="#616161", lw=1.6, ms=3.8, label="Along-Defect MTF(15 cpd, y)")
    ax1.plot(t_5, s_5, "v-", color="#2E7D32", lw=1.9, ms=4.5, label="Exact 2D Fourier Strehl (RH = 50%)")

    ax1.annotate(
        f"S = 0.50 at {t_half:.2f} s\n({sim['summary']['dry_strehl_half_tbut_frac']*100:.1f}% of TBUT)",
        xy=(t_half, 0.50), xytext=(0.12, 0.22),
        fontsize=7.5, color="#E65100", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#E65100", lw=1.1),
        bbox=dict(boxstyle="round,pad=0.20", fc="white", ec="#E65100", alpha=0.94),
    )
    ax1.text(t_bk - 0.12, 0.94, f"TBUT = {t_bk:.2f} s", fontsize=7.6, color="#B71C1C", fontweight="bold", ha="right")

    ax1.set_title("A. Pre-Breakup Wavefront Collapse (w_d = 0.35 mm, D = 4.0 mm)")
    ax1.set_xlabel("Inter-Blink Time t (s)")
    ax1.set_ylabel("Optical Quality (Strehl Ratio / MTF at 15 cpd)")
    ax1.set_xlim(0.0, 6.65)
    ax1.set_ylim(-0.02, 1.05)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="upper right", bbox_to_anchor=(0.99, 0.89), framealpha=0.95, fontsize=6.9)

    # Panel B: Uniform r = 2.0 3-Grid Celik Convergence (PDE h_min, PDE TBUT, Wave Optics Strehl)
    h_norm = np.array([4.0, 2.0, 1.0])
    pg_runs = sim["pde_gci"]["runs"]
    fext_h = sim["pde_gci"]["gci_hmin_5s"]["f_ext"]
    fext_t = sim["pde_gci"]["gci_tbut"]["f_ext"]
    err_h = np.array([abs(r["h_min_5s_um"] - fext_h) / fext_h for r in pg_runs])
    err_t = np.array([abs(r["t_tbut_s"] - fext_t) / fext_t for r in pg_runs])

    wg_runs = sim["wave_gci"]["runs"]
    fext_s = sim["wave_gci"]["gci_strehl"]["f_ext"]
    err_s = np.array([abs(r["strehl"] - fext_s) / fext_s for r in wg_runs])

    ax2.loglog(h_norm, err_h, "o-", color="#1565C0", lw=2.2, ms=6.0,
               label=f"PDE h_min(5 s) (p={sim['pde_gci']['gci_hmin_5s']['p_obs']:.2f}, GCI={sim['pde_gci']['gci_hmin_5s']['gci_fine_pct']:.3f}%)")
    ax2.loglog(h_norm, err_t, "s-", color="#2E7D32", lw=2.2, ms=6.0,
               label=f"PDE t_TBUT (p={sim['pde_gci']['gci_tbut']['p_obs']:.2f}, GCI={sim['pde_gci']['gci_tbut']['gci_fine_pct']:.3f}%)")
    ax2.loglog(h_norm, err_s, "^-", color="#6A1B9A", lw=2.1, ms=6.0,
               label=f"2D Fourier Strehl (p={sim['wave_gci']['gci_strehl']['p_obs']:.2f}, GCI={sim['wave_gci']['gci_strehl']['gci_fine_pct']:.4f}%)")
    ax2.loglog(h_norm, err_h[-1] * (h_norm ** 2.0) * 1.6, "--", color="#455A64", lw=1.2, alpha=0.75, label="O(h²) reference slope")

    ax2.set_xticks([1.0, 2.0, 4.0])
    ax2.set_xticklabels(["Fine (1×)", "Medium (2×)", "Coarse (4×)"])
    ax2.xaxis.set_minor_formatter(mticker.NullFormatter())
    ax2.invert_xaxis()
    ax2.set_title("B. Uniform r = 2.0 3-Grid Celik Convergence Verification")
    ax2.set_xlabel("Relative Discretization Spacing (h / h_fine)")
    ax2.set_ylabel("Relative Discretization Error |f(h) − f_ext| / f_ext")
    ax2.grid(True, which="both", alpha=0.25, ls="--")
    ax2.legend(loc="lower left", framealpha=0.95, fontsize=7.3)

    fig.tight_layout(pad=1.2)
    fig.savefig(PAPER_DIR / "fig2_p11_prebreakup_optics_and_gci.png", dpi=300)
    plt.close(fig)


def build_results_bundle(sim: dict, ck: dict) -> dict:
    fg_static = json.loads((P11_DIR / "formalgen_static/driver_summary.json").read_text(encoding="utf-8"))
    fg_dyn = json.loads((P11_DIR / "formalgen_dyn/driver_summary.json").read_text(encoding="utf-8"))
    la = json.loads((EVID_DIR / "lean_audit.json").read_text(encoding="utf-8")) if (EVID_DIR / "lean_audit.json").exists() else {}

    sm = sim["summary"]
    pg = sim["pde_gci"]
    wg = sim["wave_gci"]
    ws = {f"{r['wd_mm']:.3f}": r for r in sim["width_sweep"]}
    hs = {f"{int(round(r['rh']*100))}": r for r in sim["humidity_sweep"]}

    fmt = {
        "vendor_commit_short": str(fg_static["vendor_commit"])[:8],
        "fg_static_sha_short": str(fg_static["certificate_sha256"])[:12],
        "fg_dyn_sha_short": str(fg_dyn["certificate_sha256"])[:12],
        "fg_static_theorems": str(fg_static["num_theorems"]),
        "fg_static_audited": str(fg_static["num_axioms_audited"]),
        "fg_dyn_theorems": str(fg_dyn["num_theorems"]),
        "fg_dyn_audited": str(fg_dyn["num_axioms_audited"]),
        "custom_lean_count": str(la.get("audited_count", 12)),
        "checks_passed": f"{ck['passed_count']}/{ck['total_count']}",
        # Numerics & GCI
        "mass_err_max": f"{sm['pde_mass_conservation_max_err']:.2e}",
        "zero_sigma_err": f"{sm['pde_zero_sigma_ablation_max_err']:.2e}",
        "parseval_max": f"{sm['parseval_max_rel_err']:.2e}",
        "nyquist_max": f"{sm['max_nyquist_cycles_per_cell']:.3f}",
        "tear_disable_ratio": f"{sm['tear_phase_disable_ratio']:.2f}",
        "pde_hmin_f3": f"{pg['runs'][0]['h_min_5s_um']:.4f}",
        "pde_hmin_f2": f"{pg['runs'][1]['h_min_5s_um']:.4f}",
        "pde_hmin_f1": f"{pg['runs'][2]['h_min_5s_um']:.4f}",
        "pde_hmin_p": f"{pg['gci_hmin_5s']['p_obs']:.3f}",
        "pde_hmin_gci_pct": f"{pg['gci_hmin_5s']['gci_fine_pct']:.3f}",
        "pde_tbut_f3": f"{pg['runs'][0]['t_tbut_s']:.4f}",
        "pde_tbut_f2": f"{pg['runs'][1]['t_tbut_s']:.4f}",
        "pde_tbut_f1": f"{pg['runs'][2]['t_tbut_s']:.4f}",
        "pde_tbut_p": f"{pg['gci_tbut']['p_obs']:.3f}",
        "pde_tbut_gci_pct": f"{pg['gci_tbut']['gci_fine_pct']:.3f}",
        "wave_s_f3": f"{wg['runs'][0]['strehl']:.5f}",
        "wave_s_f2": f"{wg['runs'][1]['strehl']:.5f}",
        "wave_s_f1": f"{wg['runs'][2]['strehl']:.5f}",
        "wave_s_p": f"{wg['gci_strehl']['p_obs']:.2f}",
        "wave_s_gci_pct": f"{wg['gci_strehl']['gci_fine_pct']:.4f}",
        "wave_m_p": f"{wg['gci_mtf15_x']['p_obs']:.2f}",
        "wave_m_gci_pct": f"{wg['gci_mtf15_x']['gci_fine_pct']:.3f}",
        # Capillary shielding sweep
        "w0035_tau": f"{ws['0.035']['tau_cap_s']:.4f}",
        "w0035_tbut": f"{ws['0.035']['t_tbut_s']:.2f}",
        "w0035_flat": f"{ws['0.035']['t_flat_local_s']:.2f}",
        "w0035_ratio": f"{ws['0.035']['shielding_ratio']:.2f}",
        "w0035_s4": f"{ws['0.035']['strehl_4s']:.3f}",
        "w0050_tau": f"{ws['0.050']['tau_cap_s']:.3f}",
        "w0050_tbut": f"{ws['0.050']['t_tbut_s']:.2f}",
        "w0050_ratio": f"{ws['0.050']['shielding_ratio']:.2f}",
        "w0050_s4": f"{ws['0.050']['strehl_4s']:.3f}",
        "w0080_tau": f"{ws['0.080']['tau_cap_s']:.3f}",
        "w0080_tbut": f"{ws['0.080']['t_tbut_s']:.2f}",
        "w0080_ratio": f"{ws['0.080']['shielding_ratio']:.2f}",
        "w0080_s4": f"{ws['0.080']['strehl_4s']:.3f}",
        "w0150_tau": f"{ws['0.150']['tau_cap_s']:.2f}",
        "w0150_tbut": f"{ws['0.150']['t_tbut_s']:.2f}",
        "w0150_ratio": f"{ws['0.150']['shielding_ratio']:.2f}",
        "w0150_s4": f"{ws['0.150']['strehl_4s']:.3f}",
        "w0350_tau": f"{ws['0.350']['tau_cap_s']:.1f}",
        "w0350_tbut": f"{sm['mid_0p35_dry_tbut_s']:.2f}",
        "w0350_flat": f"{sm['mid_0p35_dry_flat_s']:.2f}",
        "w0350_ratio": f"{sm['mid_0p35_dry_shielding_ratio']:.3f}",
        "w0350_s4": f"{ws['0.350']['strehl_4s']:.3f}",
        "w0600_tau": f"{ws['0.600']['tau_cap_s']:.1f}",
        "w0600_tbut": f"{ws['0.600']['t_tbut_s']:.2f}",
        "w0600_ratio": f"{ws['0.600']['shielding_ratio']:.3f}",
        "w0600_s4": f"{ws['0.600']['strehl_4s']:.3f}",
        # Humidity sweep (w_d = 0.35 mm)
        "rh20_flat": f"{hs['20']['t_flat_local_s']:.2f}",
        "rh20_tbut": f"{hs['20']['t_tbut_s']:.2f}",
        "rh20_s5": f"{hs['20']['strehl_5s']:.3f}",
        "rh20_cyl5": f"{hs['20']['equiv_cyl_5s_D']:+.2f}",
        "rh50_flat": f"{hs['50']['t_flat_local_s']:.2f}",
        "rh50_tbut": f"{hs['50']['t_tbut_s']:.2f}",
        "rh50_ratio": f"{hs['50']['shielding_ratio']:.3f}",
        "rh50_s5": f"{hs['50']['strehl_5s']:.3f}",
        "rh50_cyl5": f"{hs['50']['equiv_cyl_5s_D']:+.2f}",
        "rh75_flat": f"{hs['75']['t_flat_local_s']:.2f}",
        "rh75_tbut": f"{hs['75']['t_tbut_s']:.2f}",
        "rh75_ratio": f"{hs['75']['shielding_ratio']:.3f}",
        "rh75_s5": f"{hs['75']['strehl_5s']:.3f}",
        "rh75_cyl5": f"{hs['75']['equiv_cyl_5s_D']:+.2f}",
        # Pre-breakup optical collapse
        "dry_t_s50": f"{sm['dry_t_strehl_half_s']:.2f}",
        "dry_s50_pct": f"{sm['dry_strehl_half_tbut_frac'] * 100.0:.1f}",
        "rh50_t_s50": f"{sm['rh50_t_strehl_half_s']:.2f}",
        "rh50_s50_pct": f"{sm['rh50_strehl_half_tbut_frac'] * 100.0:.1f}",
        "pb1p5_cyl": f"{sm['pre_breakup_1p5s_cyl_D']:+.3f}",
        "pb2_cyl": f"{sm['pre_breakup_2s_cyl_D']:+.3f}",
        "pb4_hmin": f"{sm['pre_breakup_4s_hmin_um']:.2f}",
        "pb4_strehl": f"{sm['pre_breakup_4s_strehl']:.3f}",
        "pb4_marechal": f"{sm['pre_breakup_4s_marechal']:.3f}",
        "pb4_mtfx": f"{sm['pre_breakup_4s_mtf15_x']:.3f}",
        "pb4_mtfy": f"{sm['pre_breakup_4s_mtf15_y']:.3f}",
        "pb4_aniso": f"{sm['pre_breakup_4s_anisotropy']:.1f}",
        "pb4_cyl": f"{sm['pre_breakup_4s_equiv_cyl_D']:+.2f}",
        "pb5_hmin": f"{sm['pre_breakup_5s_hmin_um']:.2f}",
        "pb5_tbut_pct": f"{sm['pre_breakup_5s_tbut_frac'] * 100.0:.1f}",
        "pb5_strehl": f"{sm['pre_breakup_5s_strehl']:.3f}",
        "pb5_mtfx": f"{sm['pre_breakup_5s_mtf15_x']:.3f}",
        "pb5_mtfy": f"{sm['pre_breakup_5s_mtf15_y']:.3f}",
        "pb5_aniso": f"{sm['pre_breakup_5s_anisotropy']:.1f}",
        "pb5_cyl": f"{sm['pre_breakup_5s_equiv_cyl_D']:+.2f}",
        "matrix_pairs_count": str(sm["full_matrix_4x3_count"]),
    }

    return {
        "project": "p11-tear-bv-stability-odes",
        **fmt,
        "formalgen_static": fg_static,
        "formalgen_dyn": fg_dyn,
        "lean_audit": la,
        "checks_summary": {
            "all_passed": ck["all_passed"],
            "passed_count": ck["passed_count"],
            "total_count": ck["total_count"],
        },
        "sim": sim,
    }


def main() -> int:
    sim = run_sandbox_sim()
    ck = evaluate_checks(sim)
    (EVID_DIR / "checks.json").write_text(json.dumps(ck, indent=2) + "\n", encoding="utf-8")
    make_figures(sim)
    bundle = build_results_bundle(sim, ck)
    (EVID_DIR / "results.json").write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    print(f"P11_CHECKS: {ck['passed_count']}/{ck['total_count']} (all_passed={ck['all_passed']})")
    if not ck["all_passed"]:
        for k, v in ck["checks"].items():
            if not v["passed"]:
                print(f"  FAILED: {k} -> observed={v['observed']} expected={v['expected']}", file=sys.stderr)
        return 1
    print("P11_STUDY_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
