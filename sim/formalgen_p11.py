"""P11 FormalGen native certificates:
(1) static_maps (Static.lean, exact SI: m, 1, m/s, s): Ambient humidity evaporation scaling
    J_evap = J_0 * (1 - rh), flat-film breakup time t_tbut = (h_0 - h_crit) / J_evap,
    air-tear optical path difference opd = (n_tear - 1) * delta_h, and phase error opd / lam.
(2) continuous_chain (Dyn.lean, exact SI: m, 1, 1/s, m/s): Linearized capillary-equilibrium
    tear dimple ODE (da_dimple/dt = dJ_0 * q_dry - k_cap * a_dimple, dq_dry/dt = 0 * k_cap * q_dry)
    intertwined via linear modal map (u_cap = k_cap * a_dimple - dJ_0 * q_dry, q_mode = q_dry)
    onto decoupled capillary-equilibrium relaxation du_cap/dt = -k_cap * u_cap.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
from fgo.verify import make_source_record, run_formalgen_verify


def build_p11_static_case() -> tuple[dict, dict, dict, dict]:
    excerpt = (
        "P11 Inter-Blink Tear Film Evaporation Thinning, Humidity-Scaled TBUT, and Air-Tear OPD (Exact SI: m, 1, m/s, s): "
        "Given post-blink thickness h_0 (m), clinical breakup threshold h_crit (m) with h_0 > h_crit, "
        "dry-air evaporation velocity J_0 (m/s), tear refractive index n_tear (1), wavelength lam (m), "
        "ambient relative humidity fraction rh (1), and localized tear-thickness variation delta_h (m): "
        "J_evap = J_0 * (1 - rh) (m/s); "
        "t_tbut = (h_0 - h_crit) / (J_0 * (1 - rh)) (s); "
        "opd = (n_tear - 1) * delta_h (m); "
        "opd_waves = ((n_tear - 1) * delta_h) / lam (1)."
    )
    ev = {
        "e_evap": {"basis": "printed", "source_id": "p11_tear_evap_opd_si", "quote": "J_evap = J_0 * (1 - rh) (m/s); t_tbut = (h_0 - h_crit) / (J_0 * (1 - rh)) (s)"},
        "e_opd": {"basis": "printed", "source_id": "p11_tear_evap_opd_si", "quote": "opd = (n_tear - 1) * delta_h (m); opd_waves = ((n_tear - 1) * delta_h) / lam (1)"},
    }
    source = make_source_record("p11_tear_evap_opd_si", excerpt, evidence=ev)
    objects = [
        {
            "name": "tear_env_inputs",
            "scale": "Ambient relative humidity fraction rh (1) and localized tear-thickness variation delta_h (m)",
            "fields": {"rh": "1", "delta_h": "m"},
            "bounds": {"rh": [0.05, 0.90], "delta_h": [0.0, 0.000002]},
            "conditions": [],
        },
        {
            "name": "evap_tbut_state",
            "scale": "Humidity-scaled evaporation velocity J_evap (m/s), flat-film TBUT t_tbut (s), delta_h (m)",
            "fields": {"J_evap": "m/s", "t_tbut": "s", "delta_h": "m"},
            "bounds": {
                "J_evap": [0.00000001, 0.000001],
                "t_tbut": [1.5, 600.0],
                "delta_h": [0.0, 0.000002],
            },
            "conditions": ["J_evap > 0", "t_tbut > 0"],
        },
        {
            "name": "tear_opd_outputs",
            "scale": "Evaporation J_evap (m/s), flat-film TBUT t_tbut (s), air-tear OPD (m) and wave error (1)",
            "fields": {"J_evap": "m/s", "t_tbut": "s", "opd": "m", "opd_waves": "1"},
            "bounds": {
                "J_evap": [0.00000001, 0.000001],
                "t_tbut": [1.5, 600.0],
                "opd": [0.0, 0.0000007],
                "opd_waves": [0.0, 1.4],
            },
            "conditions": ["J_evap > 0", "t_tbut > 0"],
        },
    ]
    params = {
        "h_0": {"unit": "m", "bounds": [0.0000025, 0.000006], "sign": "positive"},
        "h_crit": {"unit": "m", "bounds": [0.0000002, 0.000001], "sign": "positive"},
        "J_0": {"unit": "m/s", "bounds": [0.0000001, 0.000001], "sign": "positive"},
        "n_tear": {"unit": "1", "bounds": [1.335, 1.339], "sign": "positive"},
        "lam": {"unit": "m", "bounds": [0.0000005, 0.0000006], "sign": "positive"},
    }
    param_conds = ["h_0 > h_crit"]

    jev_expr = "J_0 * (1 - rh)"
    tbut_expr = "(h_0 - h_crit) / (J_0 * (1 - rh))"
    opd_expr = "(n_tear - 1) * delta_h"
    waves_expr = "((n_tear - 1) * delta_h) / lam"

    candidate = {
        "objects": objects,
        "params": params,
        "conditions": param_conds,
        "maps": [
            {
                "name": "f_evap_tbut",
                "src": "tear_env_inputs",
                "dst": "evap_tbut_state",
                "assignments": {"J_evap": jev_expr, "t_tbut": tbut_expr, "delta_h": "delta_h"},
                "evidence": ["e_evap"],
            },
            {
                "name": "f_tear_opd",
                "src": "evap_tbut_state",
                "dst": "tear_opd_outputs",
                "assignments": {
                    "J_evap": "J_evap",
                    "t_tbut": "t_tbut",
                    "opd": opd_expr,
                    "opd_waves": waves_expr,
                },
                "evidence": ["e_opd"],
            },
        ],
        "path": ["f_evap_tbut", "f_tear_opd"],
        "routes": [],
    }
    reference = {
        "objects": objects,
        "params": params,
        "conditions": param_conds,
        "src": "tear_env_inputs",
        "dst": "tear_opd_outputs",
        "path": ["f_evap_tbut", "f_tear_opd"],
        "outputs": {
            "J_evap": jev_expr,
            "t_tbut": tbut_expr,
            "opd": opd_expr,
            "opd_waves": waves_expr,
        },
    }

    # O0 (alphabetical): c0=J_0, c1=h_0, c2=h_crit, c3=lam, c4=n_tear
    # O1 (alphabetical): c0=delta_h, c1=rh
    # O2 (alphabetical): c0=J_evap, c1=delta_h, c2=t_tbut
    # O3 (alphabetical): c0=J_evap, c1=opd, c2=opd_waves, c3=t_tbut
    def_0 = (
        "simp only [ValidParameters, ValidO1] at hp hx\n"
        "norm_num at hp hx\n"
        "rcases hp with ⟨hJ_lo, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩\n"
        "rcases hx with ⟨_, _, _, hrh_hi⟩\n"
        "have hpos : (0 : ℝ) < p.c0 * (1 - x.c1) := by nlinarith only [hJ_lo, hrh_hi]\n"
        "exact hpos.ne'"
    )
    def_1 = (
        "simp only [ValidParameters] at hp\n"
        "rcases hp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl_pos, _, _⟩\n"
        "exact hl_pos.ne'"
    )
    def_ref = (
        "simp only [ValidParameters, ValidO1] at hp hx\n"
        "norm_num at hp hx\n"
        "rcases hp with ⟨hJ_lo, _, _, _, _, _, _, _, _, _, _, _, _, hl_pos, _, _⟩\n"
        "rcases hx with ⟨_, _, _, hrh_hi⟩\n"
        "have hpos : (0 : ℝ) < p.c0 * (1 - x.c1) := by nlinarith only [hJ_lo, hrh_hi]\n"
        "exact ⟨hl_pos.ne', hpos.ne'⟩"
    )
    preserves_0 = (
        "simp only [ValidParameters, ValidO1, ValidO2, map_0] at hp hx ⊢\n"
        "norm_num at hp hx\n"
        "rcases hp with ⟨hJ_lo, hJ_hi, hh0_lo, hh0_hi, hhc_lo, hhc_hi, _, _, _, _, _, _, _, _, _, _⟩\n"
        "rcases hx with ⟨hdh_lo, hdh_hi, hrh_lo, hrh_hi⟩\n"
        "have h1m_lo : (1 / 10 : ℝ) ≤ 1 - x.c1 := by linarith only [hrh_hi]\n"
        "have h1m_hi : 1 - x.c1 ≤ (19 / 20 : ℝ) := by linarith only [hrh_lo]\n"
        "have hJev_lo : (1 / 100000000 : ℝ) ≤ p.c0 * (1 - x.c1) := by nlinarith only [hJ_lo, h1m_lo]\n"
        "have hJev_hi : p.c0 * (1 - x.c1) ≤ (19 / 20000000 : ℝ) := by nlinarith only [hJ_lo, hJ_hi, h1m_lo, h1m_hi]\n"
        "have hJev_pos : (0 : ℝ) < p.c0 * (1 - x.c1) := by linarith only [hJev_lo]\n"
        "have hgap_lo : (3 / 2000000 : ℝ) ≤ p.c1 - p.c2 := by linarith only [hh0_lo, hhc_hi]\n"
        "have hgap_hi : p.c1 - p.c2 ≤ (29 / 5000000 : ℝ) := by linarith only [hh0_hi, hhc_lo]\n"
        "have ht_lo : (3 / 2 : ℝ) ≤ (p.c1 - p.c2) / (p.c0 * (1 - x.c1)) := by\n"
        "  rw [le_div_iff₀ hJev_pos]; nlinarith only [hgap_lo, hJev_hi]\n"
        "have ht_hi : (p.c1 - p.c2) / (p.c0 * (1 - x.c1)) ≤ (600 : ℝ) := by\n"
        "  rw [div_le_iff₀ hJev_pos]; nlinarith only [hgap_hi, hJev_lo]\n"
        "have ht_pos : (0 : ℝ) < (p.c1 - p.c2) / (p.c0 * (1 - x.c1)) := by linarith only [ht_lo]\n"
        "refine ⟨by norm_num; linarith only [hJev_lo], by norm_num; linarith only [hJev_hi], "
        "by norm_num; linarith only [hdh_lo], by norm_num; linarith only [hdh_hi], "
        "by norm_num; linarith only [ht_lo], by norm_num; linarith only [ht_hi], "
        "hJev_pos, ht_pos⟩"
    )
    preserves_1 = (
        "simp only [ValidParameters, ValidO2, ValidO3, map_1] at hp hx ⊢\n"
        "norm_num at hp hx\n"
        "rcases hp with ⟨_, _, _, _, _, _, hl_lo, hl_hi, hn_lo, hn_hi, _, _, _, hl_pos, _, _⟩\n"
        "rcases hx with ⟨hJ_lo, hJ_hi, hdh_lo, hdh_hi, ht_lo, ht_hi, hJ_pos, ht_pos⟩\n"
        "have hnm_lo : (67 / 200 : ℝ) ≤ p.c4 - 1 := by linarith only [hn_lo]\n"
        "have hnm_hi : p.c4 - 1 ≤ (339 / 1000 : ℝ) := by linarith only [hn_hi]\n"
        "have hopd_lo : (0 : ℝ) ≤ (p.c4 - 1) * x.c1 := by nlinarith only [hnm_lo, hdh_lo]\n"
        "have hopd_hi : (p.c4 - 1) * x.c1 ≤ (7 / 10000000 : ℝ) := by nlinarith only [hnm_lo, hnm_hi, hdh_lo, hdh_hi]\n"
        "have hw_lo : (0 : ℝ) ≤ ((p.c4 - 1) * x.c1) / p.c3 := div_nonneg hopd_lo hl_pos.le\n"
        "have hw_hi : ((p.c4 - 1) * x.c1) / p.c3 ≤ (7 / 5 : ℝ) := by\n"
        "  rw [div_le_iff₀ hl_pos]; nlinarith only [hopd_hi, hl_lo]\n"
        "refine ⟨by norm_num; linarith only [hJ_lo], by norm_num; linarith only [hJ_hi], "
        "by norm_num; linarith only [hopd_lo], by norm_num; linarith only [hopd_hi], "
        "by norm_num; linarith only [hw_lo], by norm_num; linarith only [hw_hi], "
        "by norm_num; linarith only [ht_lo], by norm_num; linarith only [ht_hi], "
        "hJ_pos, ht_pos⟩"
    )
    proofs = {
        "helpers": [],
        "proofs": {
            "LeanStaticComposition.defined_map_0": def_0,
            "LeanStaticComposition.defined_map_1": def_1,
            "LeanStaticComposition.defined_reference": def_ref,
            "LeanStaticComposition.preserves_map_0": preserves_0,
            "LeanStaticComposition.preserves_map_1": preserves_1,
            "LeanStaticComposition.nonempty_O1": (
                "refine ⟨⟨3 / 5000000, 7 / 2000000, 1 / 2000000, 555 / 1000000000, 1337 / 1000⟩, "
                "⟨1 / 2000000, 1 / 5⟩, ?_⟩\n"
                "norm_num [ValidParameters, ValidO1]"
            ),
            "LeanStaticComposition.candidate_equals_reference": "ext <;> rfl",
        },
    }
    return candidate, reference, source, proofs


def build_p11_dyn_case() -> tuple[dict, dict, dict, dict]:
    excerpt = (
        "P11 Linearized Capillary-Equilibrium Tear Dimple ODE (Exact SI: m, 1, 1/s, m/s): "
        "Localized tear-film dimple depth a_dimple (m) and humidity driving factor q_dry = 1 - RH (1) obey "
        "da_dimple/dt = dJ_0 * q_dry - k_cap * a_dimple and dq_dry/dt = 0 * k_cap * q_dry with capillary "
        "leveling rate k_cap > 0 (1/s) and excess dry-air evaporation dJ_0 > 0 (m/s). Under the linear "
        "modal intertwining map u_cap = k_cap * a_dimple - dJ_0 * q_dry (m/s) and q_mode = q_dry (1), "
        "the dynamics intertwine onto decoupled modes du_cap/dt = -k_cap * u_cap and dq_mode/dt = 0 * k_cap * q_mode."
    )
    ev = {
        "e_dimple": {"basis": "printed", "source_id": "p11_capillary_dimple_si", "quote": "da_dimple/dt = dJ_0 * q_dry - k_cap * a_dimple and dq_dry/dt = 0 * k_cap * q_dry"},
        "e_modal": {"basis": "printed", "source_id": "p11_capillary_dimple_si", "quote": "du_cap/dt = -k_cap * u_cap and dq_mode/dt = 0 * k_cap * q_mode"},
    }
    source = make_source_record("p11_capillary_dimple_si", excerpt, evidence=ev)
    shared_params = {
        "k_cap": {"unit": "1/s", "bounds": [0.05, 5.0], "sign": "positive", "evidence": ["e_dimple"]},
        "dJ_0": {"unit": "m/s", "bounds": [0.0000001, 0.000001], "sign": "positive", "evidence": ["e_dimple"]},
    }
    obj_phys = {
        "name": "capillary_dimple_ode",
        "scale": "Localized tear dimple depth a_dimple (m) and humidity drive q_dry = 1 - RH (1)",
        "state": {
            "a_dimple": {"unit": "m", "rate": "dJ_0 * q_dry - k_cap * a_dimple", "evidence": ["e_dimple"]},
            "q_dry": {"unit": "1", "rate": "0 * k_cap * q_dry", "evidence": ["e_dimple"]},
        },
        "inputs": {},
        "params": shared_params,
        "domains": {"a_dimple": [-0.000001, 0.00001], "q_dry": [0.05, 0.95]},
        "conditions": [],
        "outputs": {"dimple_depth": {"unit": "m", "expression": "a_dimple", "evidence": ["e_dimple"]}},
    }
    obj_mod = {
        "name": "capillary_equilibrium_modes",
        "scale": "Capillary velocity defect u_cap = k_cap*a_dimple - dJ_0*q_dry (m/s) and drive q_mode (1)",
        "state": {
            "u_cap": {"unit": "m/s", "rate": "-k_cap * u_cap", "evidence": ["e_modal"]},
            "q_mode": {"unit": "1", "rate": "0 * k_cap * q_mode", "evidence": ["e_modal"]},
        },
        "inputs": {},
        "params": shared_params,
        "domains": {"u_cap": [-0.000006, 0.00005], "q_mode": [0.05, 0.95]},
        "conditions": [],
        "outputs": {"velocity_defect": {"unit": "m/s", "expression": "u_cap", "evidence": ["e_modal"]}},
    }
    endpoint = {"alpha": {"u_cap": "k_cap * a_dimple - dJ_0 * q_dry", "q_mode": "q_dry"}, "alpha_env": {}}
    candidate = {
        "objects": [obj_phys, obj_mod],
        "parameter_conditions": [],
        "maps": [
            {
                "name": "f_capillary_modal",
                "src": "capillary_dimple_ode",
                "dst": "capillary_equilibrium_modes",
                "alpha": {"u_cap": "k_cap * a_dimple - dJ_0 * q_dry", "q_mode": "q_dry"},
                "alpha_env": {},
                "evidence": ["e_modal"],
                "reason": "Linear capillary-equilibrium modal intertwining for evaporative dimple growth",
            }
        ],
        "routes": [],
    }
    reference = {
        "objects": [obj_phys, obj_mod],
        "parameter_conditions": [],
        "src": "capillary_dimple_ode",
        "dst": "capillary_equilibrium_modes",
        "endpoint": endpoint,
    }
    # O0 (alphabetical): c0=dJ_0, c1=k_cap; O1: c0=a_dimple, c1=q_dry; O2: c0=q_mode, c1=u_cap
    preserves = (
        "simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx ⊢\n"
        "norm_num at hp hx\n"
        "rcases hp with ⟨hdJ_lo, hdJ_hi, hk_lo, hk_hi, _, _⟩\n"
        "rcases hx with ⟨ha_lo, ha_hi, hq_lo, hq_hi⟩\n"
        "have hka_lo : (-(5 / 1000000 : ℝ)) < p.c1 * x.c0 := by nlinarith only [hk_lo, hk_hi, ha_lo]\n"
        "have hka_hi : p.c1 * x.c0 < (5 / 100000 : ℝ) := by nlinarith only [hk_lo, hk_hi, ha_hi]\n"
        "have hdq_lo : (0 : ℝ) < p.c0 * x.c1 := by nlinarith only [hdJ_lo, hq_lo]\n"
        "have hdq_hi : p.c0 * x.c1 < (1 / 1000000 : ℝ) := by nlinarith only [hdJ_lo, hdJ_hi, hq_lo, hq_hi]\n"
        "exact ⟨by norm_num; linarith only [hq_lo], by norm_num; linarith only [hq_hi], "
        "by norm_num; linarith only [hka_lo, hdq_hi], by norm_num; linarith only [hka_hi, hdq_lo]⟩"
    )
    apply0_prf = "funext j\nfin_cases j <;> simp [lin0, alpha0] <;> first | (left; trivial) | ring"
    apply1_prf = "funext j\nfin_cases j <;> simp [lin1, alpha1] <;> first | (left; trivial) | ring"
    traj0_prf = (
        "intro x e t hxdom h\n"
        "have hx0 : HasDerivAt (fun r => x r 0) ((p0 * (x t 1)) + ((-1 : ℝ) * (x t 0) * p1)) t := by\n"
        "  convert hasDerivAt_pi.mp h 0 using 1 <;> simp [obj0] <;> ring\n"
        "have hx1 : HasDerivAt (fun r => x r 1) (0 : ℝ) t := by\n"
        "  convert hasDerivAt_pi.mp h 1 using 1 <;> simp [obj0]\n"
        "apply hasDerivAt_pi.mpr\n"
        "intro j\n"
        "fin_cases j\n"
        "· convert Edge0.sim_0 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx1 using 1\n"
        "  simp only [alpha0, env0, obj1]; ring\n"
        "· convert Edge0.sim_1 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx0 hx1 using 1\n"
        "  · funext r; simp only [alpha0, env0, obj1]; ring\n"
        "  · simp only [alpha0, env0, obj1]; ring"
    )
    traj1_prf = (
        "intro x e t hxdom h\n"
        "have hx0 : HasDerivAt (fun r => x r 0) ((p0 * (x t 1)) + ((-1 : ℝ) * (x t 0) * p1)) t := by\n"
        "  convert hasDerivAt_pi.mp h 0 using 1 <;> simp [obj0] <;> ring\n"
        "have hx1 : HasDerivAt (fun r => x r 1) (0 : ℝ) t := by\n"
        "  convert hasDerivAt_pi.mp h 1 using 1 <;> simp [obj0]\n"
        "apply hasDerivAt_pi.mpr\n"
        "intro j\n"
        "fin_cases j\n"
        "· convert Edge1.sim_0 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx1 using 1\n"
        "  simp only [alpha1, env1, obj1]; ring\n"
        "· convert Edge1.sim_1 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx0 hx1 using 1\n"
        "  · funext r; simp only [alpha1, env1, obj1]; ring\n"
        "  · simp only [alpha1, env1, obj1]; ring"
    )
    proofs = {
        "helpers": [],
        "proofs": {
            "LeanStaticComposition.preserves_map_0": preserves,
            "LeanStaticComposition.preserves_map_1": preserves,
            "LeanStaticComposition.nonempty_O1": (
                "refine ⟨⟨12 / 25000000, 1 / 2⟩, ⟨0, 4 / 5⟩, ?_⟩\n"
                "norm_num [ValidParameters, ValidO1]"
            ),
            "LeanStaticComposition.candidate_equals_reference": "rfl",
            "Generated.apply0": apply0_prf,
            "Generated.apply1": apply1_prf,
            "Generated.trajectory0": traj0_prf,
            "Generated.trajectory1": traj1_prf,
        },
    }
    return candidate, reference, source, proofs


def export_lean_wrapper(cert_path: Path, out_path: Path, prefix: str) -> None:
    raw = cert_path.read_text(encoding="utf-8")
    lines = []
    for ln in raw.splitlines():
        if ln.startswith("#print axioms "):
            continue
        ln = ln.replace("namespace LeanStaticComposition", f"namespace {prefix}.LeanStaticComposition")
        ln = ln.replace("end LeanStaticComposition", f"end {prefix}.LeanStaticComposition")
        ln = ln.replace("namespace Generated", f"namespace {prefix}.Generated")
        ln = ln.replace("end Generated", f"end {prefix}.Generated")
        lines.append(ln)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def run_p11_certificates() -> dict:
    p11_dir = Path("<workspace>/workspace/projects/p11")
    lean_proj = Path("<workspace>/workspace/lean/Projects")

    cand_s, ref_s, src_s, prf_s = build_p11_static_case()
    cand_d, ref_d, src_d, prf_d = build_p11_dyn_case()
    with ThreadPoolExecutor(max_workers=2) as ex:
        fs = ex.submit(run_formalgen_verify, cand_s, ref_s, src_s, "static_maps", p11_dir / "formalgen_static", prf_s)
        fd = ex.submit(run_formalgen_verify, cand_d, ref_d, src_d, "continuous_chain", p11_dir / "formalgen_dyn", prf_d)
        res_s = fs.result()
        res_d = fd.result()
    if res_s.get("status") == "passed" and res_s.get("accepted"):
        export_lean_wrapper(p11_dir / "formalgen_static/certificate.lean", lean_proj / "P11StaticCert.lean", "P11StaticFG")
    if res_d.get("status") == "passed" and res_d.get("accepted"):
        export_lean_wrapper(p11_dir / "formalgen_dyn/certificate.lean", lean_proj / "P11DynCert.lean", "P11DynFG")
    return {"static": res_s, "dyn": res_d}


if __name__ == "__main__":
    out = run_p11_certificates()
    print(json.dumps(out, indent=2))
    assert out["static"]["status"] == "passed" and out["static"]["accepted"] is True, out["static"]
    assert out["dyn"]["status"] == "passed" and out["dyn"]["accepted"] is True, out["dyn"]
    print("P11_BOTH_FORMALGEN_CERTS_ACCEPTED_OK")
