#!/usr/bin/env python3
"""Generate the four figures of paper/paper.typ as pure vector PDFs (pass --png for 300-DPI PNG copies).

Run from the repository root: python3 paper/make_figures.py

All plotted data come from the full-precision simulation output stored under "sim" in evidence/results.json. The
lubrication equation is not solved again. check_receipts() stops the run unless every rounded receipt follows from the
stored output, the convergence indices, crossing times, closed forms, gates, and Lean counts can be recomputed, and a
NumPy port of the diffraction code reproduces the stored optics of the three stored film profiles. Figures are drawn at
their placed width, so font sizes print at true size.
"""
import argparse
import json
import math
import re
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib import font_manager
from matplotlib.ticker import NullLocator

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"


def load(name):
    return json.loads((ROOT / "evidence" / name).read_text(encoding="utf-8"))


results = load("results.json")
expected = load("expected.json")
checks = load("checks.json")
audit = load("lean_audit.json")
sim = results["sim"]
summary = sim["summary"]
dry, humid = sim["time_course_dry"], sim["time_course_50"]
T_DRY, T_HUMID = summary["mid_0p35_dry_tbut_s"], summary["rh50_tbut_s"]

WIDTH = 6.80  # placed width in inches (letter page, 0.85 in side margins)

# Study inputs (micrometers, millimeters, and seconds unless noted)
H0, H_CRIT = expected["h0_um"], expected["h_crit_um"]
DN = expected["n_tear"] - 1.0
LAM_UM = expected["wavelength_nm"] * 1e-3
SPAN_MM = expected["pupil_diam_mm"]  # pupil diameter and period of the film
MOBILITY = expected["sigma_N_m"] / (3.0 * expected["mu_Pa_s"])  # m/s
J_BG, J_DEF = expected["J_bg0_um_s"], expected["J_def0_um_s"]
T_CAP = 55.0  # end time of the humidity-width runs in sim/p11_sandbox_worker.py
CPD = 15.0

BLACK = "#000000"
GRID = "#5a6772"
# Okabe-Ito colors
BLUE = "#0072B2"
GREEN = "#009E73"
ORANGE = "#E69F00"
VERMILLION = "#D55E00"
PURPLE = "#CC79A7"

MARK = dict(markeredgecolor=BLACK, markeredgewidth=0.4)
MASK = dict(facecolor="white", edgecolor="none", pad=1.0)
LEGEND = dict(frameon=True, facecolor="white", edgecolor="none", framealpha=1.0, fancybox=False, handlelength=2.2,
              handletextpad=0.5, labelspacing=0.3, columnspacing=1.4, borderpad=0.25, borderaxespad=0.2)

# Stop if Liberation Sans is missing instead of silently substituting another font.
font_manager.findfont("Liberation Sans", fallback_to_default=False)
plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "Liberation Sans",
    "mathtext.cal": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 6,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition, message):
    if not condition:
        raise ValueError(f"Receipt check failed: {message}")


def close(value, stored, tolerance=1e-9):
    return abs(value - stored) <= tolerance * max(1.0, abs(stored))


def column(rows, key):
    return np.array([row[key] for row in rows])


def marechal(sigma_opd_um):
    return np.exp(-((2.0 * math.pi * np.asarray(sigma_opd_um) / LAM_UM) ** 2))


# Recomputation ------------------------------------------------------------------------------------------------------

def convergence(coarse, middle, fine):
    """Observed order, Richardson extrapolate, and fine-grid index (%) for a refinement ratio of 2."""
    ratio = (coarse - middle) / (middle - fine)
    require(ratio > 1.0, "changes shrink under refinement")
    order = math.log2(ratio)
    factor = 2.0**order
    extrapolate = (factor * fine - middle) / (factor - 1.0)
    return order, extrapolate, 125.0 * abs((middle - fine) / fine) / (factor - 1.0)


def half_strehl_time(course):
    """First crossing of 0.50 by linear interpolation between stored samples."""
    for before, after in zip(course[:-1], course[1:]):
        if after["strehl_exact"] <= 0.50:
            share = (before["strehl_exact"] - 0.50) / (before["strehl_exact"] - after["strehl_exact"])
            return before["t_s"] + share * (after["t_s"] - before["t_s"])
    raise ValueError("The Strehl ratio never reaches 0.50")


def flux(width_mm, humidity):
    """Evaporation rate (um/s) at the cell centers of the grid that the worker uses for this width."""
    cells = 256 if width_mm <= 0.08 else 128
    x = (np.arange(cells) + 0.5) * SPAN_MM / cells - 0.5 * SPAN_MM
    bump = sum(np.exp(-0.5 * ((x - m * SPAN_MM) / width_mm) ** 2) for m in (-1, 0, 1))
    return (1.0 - humidity) * (J_BG + (J_DEF - J_BG) * bump)


def optics(x_mm, h_um, columns=256, pad=4):
    """NumPy port of the worker: Strehl ratio, both MTF values at 15 cpd, and fitted curvature (D)."""
    h = np.asarray(h_um)
    cells = len(h)
    step = SPAN_MM / columns
    grid = (np.arange(columns) + 0.5) * step - 0.5 * SPAN_MM

    # Trigonometric interpolation from the film grid to the pupil columns
    weight = np.full(cells // 2 + 1, 2.0 / cells)
    weight[0] = weight[-1] = 1.0 / cells
    phase = 2.0 * math.pi * np.outer((grid - x_mm[0]) / SPAN_MM, np.arange(cells // 2 + 1))
    film = np.real(np.exp(1j * phase) @ (np.fft.rfft(h) * weight))

    # Fraction of each cell height inside the circular pupil (rows are y, columns are x)
    chord = np.sqrt(np.maximum((0.5 * SPAN_MM) ** 2 - grid**2, 0.0))
    low = np.maximum(grid[:, None] - 0.5 * step, -chord[None, :])
    high = np.minimum(grid[:, None] + 0.5 * step, chord[None, :])
    mask = np.maximum(high - low, 0.0) / step
    total = mask.sum()
    path = DN * (film - (film * mask).sum() / total)  # micrometers

    size = (columns * pad, columns * pad)
    psf = np.abs(np.fft.fft2(mask * np.exp(2j * math.pi * path / LAM_UM), s=size)) ** 2
    clear = np.abs(np.fft.fft2(mask, s=size)) ** 2
    otf = np.fft.ifft2(psf)
    mtf = np.abs(otf / otf[0, 0])
    position = CPD / (step * 1e3 / LAM_UM * math.pi / 180.0)
    i = int(position)
    share = position - i

    square = grid**2  # mm^2
    centered = square - (square * mask).sum() / total
    curvature = 2.0 * (path * centered * mask).sum() / (centered**2 * mask).sum()  # um/mm^2, which equals 1/m
    return {
        "strehl_4s": psf.max() / clear.max(),
        "mtf15_x_4s": (1.0 - share) * mtf[0, i] + share * mtf[0, i + 1],
        "mtf15_y_4s": (1.0 - share) * mtf[i, 0] + share * mtf[i + 1, 0],
        "equiv_cyl_4s_D": curvature,
    }


# Receipt checks -----------------------------------------------------------------------------------------------------

def check_lean():
    def count(path, prefix):
        return len(re.findall("^" + re.escape(prefix), (ROOT / "lean" / path).read_text(encoding="utf-8"), re.M))

    static, dyn = "FormalGenP11StaticCertificate.lean", "FormalGenP11DynCertificate.lean"
    library = count("OptoFormalWave3/TearFilmWavefront.lean", "theorem ")
    bridges = count("Projects/P11.lean", "theorem ")
    require((library, bridges) == (9, 3), "nine library theorems and three bridges")
    require(count("Projects/P11Audit.lean", "#print axioms ") == library + bridges == audit["audited_count"],
            "axiom audit covers every companion theorem")
    return {
        "fg_static_theorems": str(count(static, "theorem ")),
        "fg_static_audited": str(count(static, "#print axioms ")),
        "fg_dyn_theorems": str(count(dyn, "theorem ")),
        "fg_dyn_audited": str(count(dyn, "#print axioms ")),
        "custom_lean_count": str(library + bridges),
    }


def receipt_texts():
    """Every rounded receipt, rebuilt from the stored full-precision output."""
    s = summary
    h_runs, w_runs = sim["pde_gci"]["runs"], sim["wave_gci"]["runs"]
    texts = {
        **check_lean(),
        "project": expected["project"],
        "vendor_commit_short": results["formalgen_static"]["vendor_commit"][:8],
        "fg_static_sha_short": results["formalgen_static"]["certificate_sha256"][:12],
        "fg_dyn_sha_short": results["formalgen_dyn"]["certificate_sha256"][:12],
        "checks_passed": f"{checks['passed_count']}/{checks['total_count']}",
        "matrix_pairs_count": str(len(sim["full_matrix_4x3"])),
        "mass_err_max": f"{s['pde_mass_conservation_max_err']:.2e}",
        "zero_sigma_err": f"{s['pde_zero_sigma_ablation_max_err']:.2e}",
        "parseval_max": f"{s['parseval_max_rel_err']:.2e}",
        "nyquist_max": f"{s['max_nyquist_cycles_per_cell']:.3f}",
        "tear_disable_ratio": f"{1.0 / s['pre_breakup_4s_strehl']:.2f}",
    }
    for k, level in enumerate(("f3", "f2", "f1")):
        texts[f"pde_hmin_{level}"] = f"{h_runs[k]['h_min_5s_um']:.4f}"
        texts[f"pde_tbut_{level}"] = f"{h_runs[k]['t_tbut_s']:.4f}"
        texts[f"wave_s_{level}"] = f"{w_runs[k]['strehl']:.5f}"
    for name, runs, key, places in (("pde_hmin", h_runs, "h_min_5s_um", (3, 3)), ("pde_tbut", h_runs, "t_tbut_s", (3, 3)),
                                    ("wave_s", w_runs, "strehl", (2, 4)), ("wave_m", w_runs, "mtf15_x", (2, 3))):
        order, _, index = convergence(*column(runs, key))
        texts[f"{name}_p"] = f"{order:.{places[0]}f}"
        texts[f"{name}_gci_pct"] = f"{index:.{places[1]}f}"

    sweep = {row["wd_mm"]: row for row in sim["width_sweep"]}
    for width, name, tau_places, ratio_places in ((0.035, "w0035", 4, 2), (0.05, "w0050", 3, 2), (0.08, "w0080", 3, 2),
                                                  (0.15, "w0150", 2, 2), (0.35, "w0350", 1, 3), (0.6, "w0600", 1, 3)):
        row = sweep[width]
        texts[f"{name}_tau"] = f"{row['tau_cap_s']:.{tau_places}f}"
        texts[f"{name}_tbut"] = f"{row['t_tbut_s']:.2f}"
        texts[f"{name}_ratio"] = f"{row['shielding_ratio']:.{ratio_places}f}"
        texts[f"{name}_s4"] = f"{row['strehl_4s']:.3f}"
    texts["w0035_flat"] = f"{sweep[0.035]['t_flat_local_s']:.2f}"
    texts["w0350_flat"] = f"{s['mid_0p35_dry_flat_s']:.2f}"

    for row in sim["humidity_sweep"]:
        name = f"rh{round(100 * row['rh'])}"
        texts[f"{name}_flat"] = f"{row['t_flat_local_s']:.2f}"
        texts[f"{name}_tbut"] = f"{row['t_tbut_s']:.2f}"
        texts[f"{name}_s5"] = f"{row['strehl_5s']:.3f}"
        texts[f"{name}_cyl5"] = f"{row['equiv_cyl_5s_D']:+.2f}"
        if name != "rh20":
            texts[f"{name}_ratio"] = f"{row['shielding_ratio']:.3f}"

    for name, course, end in (("dry", dry, T_DRY), ("rh50", humid, T_HUMID)):
        crossing = half_strehl_time(course)
        texts[f"{name}_t_s50"] = f"{crossing:.2f}"
        texts[f"{name}_s50_pct"] = f"{100 * crossing / end:.1f}"
    at = {row["t_s"]: row for row in dry}
    texts["pb1p5_cyl"] = f"{at[1.5]['equiv_cyl_D']:+.3f}"
    texts["pb2_cyl"] = f"{at[2.0]['equiv_cyl_D']:+.3f}"
    texts["pb4_marechal"] = f"{at[4.0]['strehl_marechal']:.3f}"
    texts["pb5_tbut_pct"] = f"{100 * 5.0 / T_DRY:.1f}"
    for name, row in (("pb4", at[4.0]), ("pb5", at[5.0])):
        texts[f"{name}_hmin"] = f"{row['h_min_um']:.2f}"
        texts[f"{name}_strehl"] = f"{row['strehl_exact']:.3f}"
        texts[f"{name}_mtfx"] = f"{row['mtf15_x']:.3f}"
        texts[f"{name}_mtfy"] = f"{row['mtf15_y']:.3f}"
        texts[f"{name}_aniso"] = f"{row['mtf15_y'] / row['mtf15_x']:.1f}"
        texts[f"{name}_cyl"] = f"{row['equiv_cyl_D']:+.2f}"
    return texts


def check_gates():
    limits = expected["checks"]
    require(checks["all_passed"] and checks["passed_count"] == checks["total_count"] == 20, "20 recorded checks")
    require(len(limits) == 18, "18 limits in expected.json")
    for name, limit in limits.items():
        observed = checks["checks"][name]["observed"]
        (kind, bound), = limit.items()
        passed = observed is bound if kind == "must_be" else observed <= bound if kind.startswith("max") else observed >= bound
        require(passed and checks["checks"][name]["expected"] == limit, f"gate {name}")


def check_model():
    """Closed forms and statements in the text that no rounded receipt covers."""
    for row in [*sim["width_sweep"], *sim["full_matrix_4x3"]]:
        local = (H0 - H_CRIT) / flux(row["wd_mm"], row.get("rh", 0.20)).max()
        require(close(local, row["t_flat_local_s"]), f"flat-film time at {row['wd_mm']} mm")
        require(close(row["t_tbut_s"] / local, row["shielding_ratio"]), f"ratio at {row['wd_mm']} mm")
    for row in sim["width_sweep"]:
        require(close((row["wd_mm"] * 1e-3) ** 4 / (MOBILITY * (H0 * 1e-6) ** 3), row["tau_cap_s"]), "capillary time")
    for row in [*dry, *humid]:
        require(row["h_min_um"] > H_CRIT, f"state at {row['t_s']} s lies before the threshold")
        require(close(marechal(row["sigma_opd_um"]), row["strehl_marechal"]), f"Marechal value at {row['t_s']} s")
    capped = [(row["wd_mm"], row["rh"]) for row in sim["full_matrix_4x3"] if row["t_tbut_s"] >= T_CAP]
    require(capped == [(0.035, 0.75)], f"only one run stops at the end time: {capped}")
    require(math.isclose(dry[1]["t_s"], 0.5) and math.isclose(humid[1]["t_s"], 1.0), "sample spacing 0.5 and 1.0 s")


def check_profiles():
    """Mass balance and optics of the three stored film profiles."""
    sweep = {row["wd_mm"]: row for row in sim["width_sweep"]}
    for profile in sim["profiles_4s"].values():
        width = profile["wd_mm"]
        mean = H0 - 4.0 * flux(width, 0.20).mean()
        require(close(np.mean(profile["h_um"]), mean), f"mass balance at {width} mm")
        for key, value in optics(np.array(profile["x_mm"]), profile["h_um"]).items():
            require(close(value, sweep[width][key]), f"{key} at {width} mm: {value} against {sweep[width][key]}")


def check_receipts():
    texts = receipt_texts()
    stored = {key: value for key, value in results.items() if isinstance(value, str)}
    wrong = [f"{key}: computed {texts.get(key)}, stored {stored.get(key)}" for key in sorted(set(texts) | set(stored))
             if texts.get(key) != stored.get(key)]
    require(not wrong, "\n  " + "\n  ".join(wrong))
    check_gates()
    check_model()
    check_profiles()
    print(f"Receipts agree: {len(texts)} rounded values, 18 gates, and three recomputed optical states")


# Figures ------------------------------------------------------------------------------------------------------------

def add_axes_inches(fig, left, bottom, width, height):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax):
    ax.grid(linestyle="--", linewidth=0.5, color=GRID, alpha=0.3)


def save(fig, name, write_png):
    """Write the vector PDF embedded in the paper and, on request, a 300-DPI PNG."""
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if write_png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def fig1_capillary_shielding(write_png):
    """Film profiles at 4 s and the threshold time across streak widths at 20% humidity."""
    fig = plt.figure(figsize=(WIDTH, 2.80))
    height = 2.02

    ax = add_axes_inches(fig, 0.45, 0.45, 2.85, height)
    ax.axhline(H0, linestyle=":", linewidth=1.0, color=BLACK, zorder=2)
    ax.axhline(H_CRIT, linestyle="--", linewidth=1.0, color=BLACK, zorder=2)
    for name, color, style in (("narrow_0p035", GREEN, "-"), ("mid_0p35", BLUE, "-"), ("wide_0p60", VERMILLION, "--")):
        profile = sim["profiles_4s"][name]
        ax.plot(profile["x_mm"], profile["h_um"], linewidth=1.7, linestyle=style, color=color, zorder=4,
                label=f"{profile['wd_mm']:.3f} mm" if profile["wd_mm"] < 0.1 else f"{profile['wd_mm']:.2f} mm")
    ax.text(1.95, H0 + 0.20, f"Initial film, {H0:.2f} µm", ha="right", va="center", bbox=MASK, zorder=2.5)
    ax.text(1.95, H_CRIT - 0.24, f"Model threshold, {H_CRIT:.2f} µm", ha="right", va="center", bbox=MASK, zorder=2.5)
    ax.set_xlim(-2, 2)
    ax.set_xticks([-2, -1, 0, 1, 2], ["−2", "−1", "0", "1", "2"])
    ax.set_ylim(0, 4)
    ax.set_yticks([0, 1, 2, 3, 4])
    ax.set_xlabel("Horizontal position x (mm)")
    ax.set_ylabel("Film thickness (µm)")
    ax.set_title("(a) Film at 4.0 s, 20% humidity")
    add_grid(ax)
    ax.legend(loc="lower left", bbox_to_anchor=(0.01, 0.155), **LEGEND)

    ax = add_axes_inches(fig, 3.92, 0.45, 2.75, height)
    rows = sim["width_sweep"]
    widths, times = column(rows, "wd_mm"), column(rows, "t_tbut_s")
    ax.plot(widths, times, linewidth=1.6, color=BLUE, marker="o", markersize=4.5, zorder=4, label="Lubrication model", **MARK)
    ax.plot(widths, column(rows, "t_flat_local_s"), linewidth=1.2, linestyle="--", color=BLACK, zorder=3,
            label="Flat-film reference")
    ratios = dict(zip(widths, column(rows, "shielding_ratio")))
    for width, places, stretch, rise, side in ((0.035, 2, 1.12, 0.0, "left"), (0.05, 2, 1.12, 0.3, "left"),
                                               (0.08, 2, 1.12, 0.3, "left"), (0.15, 2, 1.05, 1.1, "left"),
                                               (0.6, 3, 1.15, 1.4, "right")):
        time = times[list(widths).index(width)]
        ax.text(width * stretch, time + rise, f"{ratios[width]:.{places}f}×", ha=side, va="center", bbox=MASK, zorder=2.5)
    ax.set_xscale("log")
    ax.set_xlim(0.030, 0.72)
    ax.set_xticks([0.05, 0.1, 0.2, 0.4], ["0.05", "0.1", "0.2", "0.4"])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.set_ylim(0, 18.5)
    ax.set_yticks([0, 5, 10, 15])
    ax.set_xlabel(r"Streak width $w_d$ (mm)")
    ax.set_ylabel("Threshold time (s)")
    ax.set_title("(b) Narrow streaks last longer")
    add_grid(ax)
    ax.legend(loc="upper right", **LEGEND)
    save(fig, "fig1_capillary_shielding", write_png)


def fig2_refinement(write_png):
    """Distance from the Richardson extrapolate for two film outputs and two optical outputs."""
    fig = plt.figure(figsize=(WIDTH, 2.65))
    spacing = np.array([1.0, 0.5, 0.25])

    def draw(ax, runs, key, label, color, marker):
        values = column(runs, key)
        order, extrapolate, _ = convergence(*values)
        error = 100.0 * np.abs(values - extrapolate) / extrapolate
        ax.plot(spacing, error, linewidth=1.6, color=color, marker=marker, markersize=4.5, zorder=4,
                label=f"{label}, order {order:.2f}", **MARK)
        return error

    film = add_axes_inches(fig, 0.62, 0.45, 2.70, 1.87)
    light = add_axes_inches(fig, 4.00, 0.45, 2.70, 1.87)
    start = draw(film, sim["pde_gci"]["runs"], "h_min_5s_um", "Minimum thickness at 5 s", BLUE, "o")[0]
    draw(film, sim["pde_gci"]["runs"], "t_tbut_s", "Threshold time", GREEN, "s")
    film.plot(spacing, 1.6 * start * spacing**2, linewidth=1.0, linestyle="--", color=BLACK, zorder=3, label="Order 2 slope")
    draw(light, sim["wave_gci"]["runs"], "mtf15_x", "MTF across streak", ORANGE, "^")
    start = draw(light, sim["wave_gci"]["runs"], "strehl", "Strehl ratio", PURPLE, "D")[0]
    light.plot(spacing, 0.6 * start * spacing**2, linewidth=1.0, linestyle="--", color=BLACK, zorder=3, label="Order 2 slope")

    for ax, ticks, label, title in (
        (film, ["64", "128", "256"], "Film cells (time step 0.10, 0.05, 0.025 s)", "(a) Lubrication solver"),
        (light, ["128", "256", "512"], "Pupil columns", "(b) Diffraction at 2.0 s"),
    ):
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(1.15, 0.22)
        ax.set_xticks(spacing, ticks)
        ax.set_ylim(0.0004, 10)
        ax.set_yticks([0.001, 0.01, 0.1, 1, 10], ["0.001", "0.01", "0.1", "1", "10"])
        ax.xaxis.set_minor_locator(NullLocator())
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_xlabel(label)
        ax.set_title(title)
        add_grid(ax)
    film.set_ylabel("Distance from extrapolate (%)")
    film.legend(loc="lower left", **LEGEND)
    light.legend(loc="upper left", **LEGEND)
    save(fig, "fig2_refinement", write_png)


def fig3_time_course(write_png):
    """Optical quality of the 0.35 mm streak, in seconds and as a share of the threshold time."""
    fig = plt.figure(figsize=(WIDTH, 3.05))
    height = 2.00

    ax = add_axes_inches(fig, 0.62, 0.45, 3.53, height)
    t = column(dry, "t_s")
    ax.axhline(0.5, linestyle=":", linewidth=1.0, color=BLACK, zorder=2)
    ax.axvline(T_DRY, linestyle="--", linewidth=1.0, color=BLACK, zorder=2)
    for key, label, color, marker, style in (
        ("strehl_exact", "Computed Strehl ratio", BLUE, "o", "-"),
        ("strehl_marechal", "Maréchal approximation", VERMILLION, "s", ":"),
        ("mtf15_x", "MTF across streak", ORANGE, "^", "-"),
        ("mtf15_y", "MTF along streak", BLACK, "d", "--"),
    ):
        ax.plot(t, column(dry, key), linewidth=1.5, linestyle=style, color=color, marker=marker, markersize=4, zorder=4,
                label=label, **MARK)
    crossing = half_strehl_time(dry)
    ax.plot([crossing], [0.5], marker="o", markersize=7, markerfacecolor="none", markeredgecolor=BLACK,
            markeredgewidth=1.1, zorder=5)
    ax.text(2.12, 0.585, f"Strehl ratio 0.50 at {crossing:.2f} s", ha="left", va="center", bbox=MASK, zorder=2.5)
    ax.text(T_DRY - 0.10, 0.70, f"Threshold at {T_DRY:.2f} s", ha="right", va="center", bbox=MASK, zorder=2.5)
    ax.set_xlim(0, 6.7)
    ax.set_xticks([0, 1, 2, 3, 4, 5, 6])
    ax.set_ylim(0, 1.05)
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1.0], ["0", "0.25", "0.50", "0.75", "1.00"])
    ax.set_xlabel("Time (s)")
    ax.set_ylabel("Strehl ratio or MTF at 15 cpd")
    ax.set_title("(a) 20% relative humidity")
    add_grid(ax)
    handles, labels = ax.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 0.995), ncol=4, **LEGEND)

    ax = add_axes_inches(fig, 4.75, 0.45, 1.92, height)
    ax.axhline(0.5, linestyle=":", linewidth=1.0, color=BLACK, zorder=2)
    for course, end, label, color, marker in ((dry, T_DRY, "20% humidity", BLUE, "o"),
                                              (humid, T_HUMID, "50% humidity", GREEN, "v")):
        ax.plot(100 * column(course, "t_s") / end, column(course, "strehl_exact"), linewidth=1.5, color=color,
                marker=marker, markersize=4, zorder=4, label=label, **MARK)
        ax.plot([100 * half_strehl_time(course) / end], [0.5], marker="o", markersize=7, markerfacecolor="none",
                markeredgecolor=BLACK, markeredgewidth=1.1, zorder=5)
    ax.set_xlim(0, 100)
    ax.set_xticks([0, 25, 50, 75, 100])
    ax.set_ylim(0, 1.05)
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1.0], ["0", "0.25", "0.50", "0.75", "1.00"])
    ax.set_xlabel("Time (% of threshold time)")
    ax.set_ylabel("Computed Strehl ratio")
    ax.set_title("(b) Two humidities")
    add_grid(ax)
    ax.legend(loc="upper right", **LEGEND)
    save(fig, "fig3_time_course", write_png)


def fig4_marechal_curvature(write_png):
    """Strehl ratio against path error with the Marechal curve, and growth of the fitted curvature."""
    fig = plt.figure(figsize=(WIDTH, 2.75))
    height = 1.97
    cases = ((dry, "20% humidity", BLUE, "o"), (humid, "50% humidity", GREEN, "v"))

    ax = add_axes_inches(fig, 0.62, 0.45, 2.72, height)
    sigma = np.linspace(0.0, 0.275, 400)
    ax.plot(sigma, marechal(sigma), linewidth=1.5, linestyle="--", color=VERMILLION, zorder=3, label="Maréchal")
    for course, label, color, marker in cases:
        ax.plot(column(course, "sigma_opd_um"), column(course, "strehl_exact"), linestyle="none", color=color,
                marker=marker, markersize=4.5, zorder=4, label=f"Computed, {label}", **MARK)
    row = next(row for row in dry if row["t_s"] == 4.0)
    ax.annotate("", xy=(row["sigma_opd_um"], row["strehl_marechal"]), xytext=(row["sigma_opd_um"], row["strehl_exact"]),
                arrowprops=dict(arrowstyle="<->", color=BLACK, linewidth=0.7, shrinkA=3, shrinkB=1, mutation_scale=7), zorder=5)
    ax.text(row["sigma_opd_um"] + 0.006, 0.075, f"{row['strehl_exact'] / row['strehl_marechal']:.1f}× at 4.0 s",
            ha="left", va="center", bbox=MASK, zorder=2.5)
    ax.set_yscale("log")
    ax.set_xlim(0, 0.28)
    ax.set_xticks([0, 0.05, 0.10, 0.15, 0.20, 0.25], ["0", "0.05", "0.10", "0.15", "0.20", "0.25"])
    ax.set_ylim(5e-5, 2)
    ax.set_yticks([1e-4, 1e-3, 1e-2, 1e-1, 1], ["0.0001", "0.001", "0.01", "0.1", "1"])
    ax.yaxis.set_minor_locator(NullLocator())
    ax.set_xlabel("RMS optical path error (µm)")
    ax.set_ylabel("Strehl ratio")
    ax.set_title("(a) Departure from Maréchal")
    add_grid(ax)
    ax.legend(loc="lower left", **LEGEND)

    ax = add_axes_inches(fig, 3.95, 0.45, 2.72, height)
    for course, label, color, marker in cases:
        ax.plot(column(course, "t_s"), column(course, "equiv_cyl_D"), linewidth=1.5, color=color, marker=marker,
                markersize=4, zorder=4, label=label, **MARK)
    ax.set_xlim(0, 10.4)
    ax.set_xticks([0, 2, 4, 6, 8, 10])
    ax.set_ylim(0, 0.45)
    ax.set_yticks([0, 0.1, 0.2, 0.3, 0.4], ["0", "0.1", "0.2", "0.3", "0.4"])
    ax.set_xlabel("Time (s)")
    ax.set_ylabel("Fitted path curvature (D)")
    ax.set_title("(b) Steady growth of curvature")
    add_grid(ax)
    ax.legend(loc="upper left", **LEGEND)
    save(fig, "fig4_marechal_curvature", write_png)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Check the receipts and draw the paper figures.")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG copies")
    png = parser.parse_args().png
    check_receipts()
    fig1_capillary_shielding(png)
    fig2_refinement(png)
    fig3_time_course(png)
    fig4_marechal_curvature(png)
