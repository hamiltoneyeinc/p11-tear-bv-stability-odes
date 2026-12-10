import OptoFormalWave3.TearFilmWavefront
import Projects.P11StaticCert
import Projects.P11DynCert

namespace Projects.P11

open OptoFormalWave3.TearFilmWavefront

/-- Bridge 1: Unmodified FormalGen `P11StaticFG.Candidate` agrees identically with `evapRate`,
`flatTBUT`, and `tearOPD` and certifies strictly positive TBUT in `[1.5, 600] s` and bounded
OPD wave error `≤ 1.4 waves` across the full clinical box.
(FormalGen alphabetical slots: `O0 = (J_0, h_0, h_crit, lam, n_tear)`, `O1 = (delta_h, rh)`,
`O3 = (J_evap, opd, opd_waves, t_tbut)`.) -/
theorem p11_fg_static_bridge_tbut_and_opd
    (p : P11StaticFG.LeanStaticComposition.O0)
    (x : P11StaticFG.LeanStaticComposition.O1)
    (hp : P11StaticFG.LeanStaticComposition.ValidParameters p)
    (hx : P11StaticFG.LeanStaticComposition.ValidO1 p x) :
    (P11StaticFG.LeanStaticComposition.Candidate p x).c0 = evapRate p.c0 x.c1 ∧
    (P11StaticFG.LeanStaticComposition.Candidate p x).c1 = tearOPD p.c4 x.c0 ∧
    (P11StaticFG.LeanStaticComposition.Candidate p x).c3 = flatTBUT p.c1 p.c2 (evapRate p.c0 x.c1) ∧
    (3 / 2 : ℝ) ≤ (P11StaticFG.LeanStaticComposition.Candidate p x).c3 ∧
    (P11StaticFG.LeanStaticComposition.Candidate p x).c2 ≤ (7 / 5 : ℝ) := by
  have h1 := P11StaticFG.LeanStaticComposition.preserves_map_0 p x hp hx
  have h2 := P11StaticFG.LeanStaticComposition.preserves_map_1 p
      (P11StaticFG.LeanStaticComposition.map_0 p x) hp h1
  have hc0 : (P11StaticFG.LeanStaticComposition.Candidate p x).c0 = evapRate p.c0 x.c1 := by
    simp only [P11StaticFG.LeanStaticComposition.Candidate,
      P11StaticFG.LeanStaticComposition.map_0, P11StaticFG.LeanStaticComposition.map_1, evapRate]
  have hc1 : (P11StaticFG.LeanStaticComposition.Candidate p x).c1 = tearOPD p.c4 x.c0 := by
    simp only [P11StaticFG.LeanStaticComposition.Candidate,
      P11StaticFG.LeanStaticComposition.map_0, P11StaticFG.LeanStaticComposition.map_1, tearOPD]
  have hc3 : (P11StaticFG.LeanStaticComposition.Candidate p x).c3 =
      flatTBUT p.c1 p.c2 (evapRate p.c0 x.c1) := by
    simp only [P11StaticFG.LeanStaticComposition.Candidate,
      P11StaticFG.LeanStaticComposition.map_0, P11StaticFG.LeanStaticComposition.map_1,
      flatTBUT, evapRate]
  simp only [P11StaticFG.LeanStaticComposition.ValidO3] at h2
  norm_num at h2
  rcases h2 with ⟨_, _, _, _, _, hw_hi, ht_lo, _, _, _⟩
  refine ⟨hc0, hc1, hc3, ?_, ?_⟩
  · dsimp only [P11StaticFG.LeanStaticComposition.Candidate]; linarith only [ht_lo]
  · dsimp only [P11StaticFG.LeanStaticComposition.Candidate]; linarith only [hw_hi]

/-- Bridge 2: Across any two valid humidity inputs `x1.c1 < x2.c1` in the certified
`P11StaticFG` box, drier air strictly shortens the certified FormalGen breakup time `Candidate.c3`. -/
theorem p11_fg_static_bridge_dry_air_penalty
    (p : P11StaticFG.LeanStaticComposition.O0)
    (x1 x2 : P11StaticFG.LeanStaticComposition.O1)
    (hp : P11StaticFG.LeanStaticComposition.ValidParameters p)
    (hx2 : P11StaticFG.LeanStaticComposition.ValidO1 p x2)
    (hdry : x1.c1 < x2.c1) :
    (P11StaticFG.LeanStaticComposition.Candidate p x1).c3 <
      (P11StaticFG.LeanStaticComposition.Candidate p x2).c3 := by
  simp only [P11StaticFG.LeanStaticComposition.ValidParameters] at hp
  simp only [P11StaticFG.LeanStaticComposition.ValidO1] at hx2
  norm_num at hp hx2
  rcases hp with ⟨hJ_lo, _, hh0_lo, _, _, hhc_hi, _, _, _, _, _, _, _, _, _, _⟩
  rcases hx2 with ⟨_, _, _, hrh2_hi⟩
  have hh : p.c2 < p.c1 := by linarith only [hh0_lo, hhc_hi]
  have hJ : 0 < p.c0 := by linarith only [hJ_lo]
  have hrh2_lt1 : x2.c1 < 1 := by linarith only [hrh2_hi]
  have hmono := flat_tbut_strict_mono_rh p.c1 p.c2 p.c0 x1.c1 x2.c1 hh hJ hdry hrh2_lt1
  simpa only [P11StaticFG.LeanStaticComposition.Candidate,
    P11StaticFG.LeanStaticComposition.map_0, P11StaticFG.LeanStaticComposition.map_1,
    flatTBUT, evapRate] using hmono

/-- Bridge 3: Unmodified FormalGen `P11DynFG.Candidate` maps any physical capillary-dimple state
`(a, q)` to the exact capillary-equilibrium velocity defect `u_cap = k_cap * a - dJ_0 * q` while
preserving the certified open modal box `ValidO2`.
(FormalGen alphabetical slots: `O0 = (dJ_0, k_cap)`, `O1 = (a_dimple, q_dry)`, `O2 = (q_mode, u_cap)`.) -/
theorem p11_fg_dyn_bridge_capillary_equilibrium
    (p : P11DynFG.LeanStaticComposition.O0)
    (x : P11DynFG.LeanStaticComposition.O1)
    (hp : P11DynFG.LeanStaticComposition.ValidParameters p)
    (hx : P11DynFG.LeanStaticComposition.ValidO1 p x) :
    (P11DynFG.LeanStaticComposition.Candidate p x).c0 = x.c1 ∧
    (P11DynFG.LeanStaticComposition.Candidate p x).c1 = p.c1 * x.c0 - p.c0 * x.c1 ∧
    P11DynFG.LeanStaticComposition.ValidO2 p (P11DynFG.LeanStaticComposition.Candidate p x) := by
  have h1 := P11DynFG.LeanStaticComposition.preserves_map_0 p x hp hx
  have hc0 : (P11DynFG.LeanStaticComposition.Candidate p x).c0 = x.c1 := by
    simp only [P11DynFG.LeanStaticComposition.Candidate, P11DynFG.LeanStaticComposition.map_0]
  have hc1 : (P11DynFG.LeanStaticComposition.Candidate p x).c1 = p.c1 * x.c0 - p.c0 * x.c1 := by
    simp only [P11DynFG.LeanStaticComposition.Candidate, P11DynFG.LeanStaticComposition.map_0]
  exact ⟨hc0, hc1, h1⟩

end Projects.P11
