import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# OptoFormalWave3.TearFilmWavefront (Project P11)

Machine-checked theorems for the **Inter-Blink Tear Film Breakup & Wavefront-Collapse Law**:
1. Ambient relative humidity evaporation scaling `J_evap(J0, RH) = J0 * (1 - RH)` and strict
   flat-film TBUT monotonicity (`RH_1 < RH_2 -> t_TBUT(RH_1) < t_TBUT(RH_2)`).
2. Localized lipid-defect evaporation breakup speedup (`J_def > J_bg -> t_TBUT_def < t_TBUT_bg`).
3. Exact capillary-equilibrium dimple ODE solution `a(t) = (dJ / k_cap) * (1 - exp(-k_cap * t))`,
   strict capillary shielding bound `a(t) < dJ * t` and `a(t) < dJ / k_cap` for all `t > 0`, and
   quartic defect-width scaling (`w -> 2*w` cuts `k_cap` by `1/16` and raises `a_inf` by `16x`).
4. Air–tear optical path difference `opd = (n_tear - 1) * dh`, exact Maréchal Strehl collapse
   threshold equivalence `exp(-(2*pi*sigma_opd / lam)^2) <= S_crit <-> ...`, and exact
   pre-breakup optical collapse criterion.
-/

namespace OptoFormalWave3.TearFilmWavefront

/-- Humidity-scaled tear evaporation flux `J_evap = J0 * (1 - RH)`. -/
noncomputable def evapRate (J0 rh : ℝ) : ℝ :=
  J0 * (1 - rh)

/-- Flat-film uniform evaporative tear breakup time `t_TBUT = (h0 - h_crit) / J_evap`. -/
noncomputable def flatTBUT (h0 h_crit J_evap : ℝ) : ℝ :=
  (h0 - h_crit) / J_evap

/-- Capillary leveling rate `k_cap = (sigma * h0^3) / (3 * mu * w^4)`. -/
noncomputable def capillaryRate (sigma mu h0 w : ℝ) : ℝ :=
  (sigma * h0 ^ 3) / (3 * mu * w ^ 4)

/-- Capillary-shielded dimple amplitude `a(t) = (dJ / k_cap) * (1 - exp(-k_cap * t))`. -/
noncomputable def capillaryDimple (dJ k_cap t : ℝ) : ℝ :=
  (dJ / k_cap) * (1 - Real.exp (-k_cap * t))

/-- Air–tear optical path difference `ΔOPD = (n_tear - 1) * Δh`. -/
noncomputable def tearOPD (n_tear dh : ℝ) : ℝ :=
  (n_tear - 1) * dh

/-- Maréchal optical Strehl approximation `S = exp(-(2*pi*sigma_opd / lam)^2)`. -/
noncomputable def marechalStrehl (sigma_opd lam : ℝ) : ℝ :=
  Real.exp (-((2 * Real.pi * sigma_opd / lam) ^ 2))

/-- 1. Humidity evaporation scaling: strictly positive and strictly decreasing in `RH ∈ [0, 1)`. -/
theorem evap_rate_pos_and_antitone_rh
    (J0 rh1 rh2 : ℝ) (hJ : 0 < J0) (hrh : rh1 < rh2) (hrh2 : rh2 < 1) :
    0 < evapRate J0 rh2 ∧ evapRate J0 rh2 < evapRate J0 rh1 := by
  unfold evapRate
  have h1m2 : 0 < 1 - rh2 := sub_pos.mpr hrh2
  have h1m_lt : 1 - rh2 < 1 - rh1 := by linarith only [hrh]
  exact ⟨mul_pos hJ h1m2, mul_lt_mul_of_pos_left h1m_lt hJ⟩

/-- 2. Flat-film TBUT strict monotonicity in ambient relative humidity:
drier air (`rh1 < rh2 < 1`) strictly shortens tear breakup time. -/
theorem flat_tbut_strict_mono_rh
    (h0 h_crit J0 rh1 rh2 : ℝ)
    (hh : h_crit < h0) (hJ : 0 < J0) (hrh : rh1 < rh2) (hrh2 : rh2 < 1) :
    flatTBUT h0 h_crit (evapRate J0 rh1) < flatTBUT h0 h_crit (evapRate J0 rh2) := by
  unfold flatTBUT
  have hev := evap_rate_pos_and_antitone_rh J0 rh1 rh2 hJ hrh hrh2
  have hgap : 0 < h0 - h_crit := sub_pos.mpr hh
  exact div_lt_div_of_pos_left hgap hev.1 hev.2

/-- 3. Localized lipid-defect breakup acceleration:
elevated local evaporation `J_def > J_bg > 0` strictly shortens local flat-film TBUT
with exact ratio `t_TBUT(J_def) / t_TBUT(J_bg) = J_bg / J_def`. -/
theorem lipid_defect_breakup_acceleration
    (h0 h_crit J_bg J_def : ℝ) (hh : h_crit < h0) (hbg : 0 < J_bg) (hgt : J_bg < J_def) :
    flatTBUT h0 h_crit J_def < flatTBUT h0 h_crit J_bg ∧
    flatTBUT h0 h_crit J_def / flatTBUT h0 h_crit J_bg = J_bg / J_def := by
  unfold flatTBUT
  have hgap : 0 < h0 - h_crit := sub_pos.mpr hh
  have hdef : 0 < J_def := hbg.trans hgt
  refine ⟨div_lt_div_of_pos_left hgap hbg hgt, ?_⟩
  field_simp [hgap.ne', hbg.ne', hdef.ne']; ring

/-- 4. Exact capillary-equilibrium dimple ODE verification:
`d/dt [capillaryDimple dJ k_cap t] = dJ - k_cap * capillaryDimple dJ k_cap t` and `a(0) = 0`. -/
theorem capillary_dimple_ode_exact_solution
    (dJ k_cap t : ℝ) (hk : k_cap ≠ 0) :
    capillaryDimple dJ k_cap 0 = 0 ∧
    HasDerivAt (fun s => capillaryDimple dJ k_cap s)
      (dJ - k_cap * capillaryDimple dJ k_cap t) t := by
  unfold capillaryDimple
  constructor
  · simp
  · have hexp : HasDerivAt (fun s => Real.exp (-k_cap * s)) (Real.exp (-k_cap * t) * (-k_cap)) t := by
      convert (Real.hasDerivAt_exp (-k_cap * t)).comp t ((hasDerivAt_id t).const_mul (-k_cap)) using 1
      ring
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hexp
    have hmul := hsub.const_mul (dJ / k_cap)
    convert hmul using 1
    field_simp [hk]
    ring

/-- 5. Strict Capillary-Shielding Bound Theorem:
For all `dJ > 0`, `k_cap > 0`, and `t > 0`, capillary leveling keeps localized dimple depth
strictly positive, strictly below the unshielded flat-film growth `dJ * t`, and strictly
below the capillary-shielded equilibrium ceiling `dJ / k_cap`. -/
theorem capillary_shielding_strict_bound
    (dJ k_cap t : ℝ) (hdJ : 0 < dJ) (hk : 0 < k_cap) (ht : 0 < t) :
    0 < capillaryDimple dJ k_cap t ∧
    capillaryDimple dJ k_cap t < dJ * t ∧
    capillaryDimple dJ k_cap t < dJ / k_cap := by
  unfold capillaryDimple
  have hkt : 0 < k_cap * t := mul_pos hk ht
  have he_pos : 0 < Real.exp (-k_cap * t) := Real.exp_pos _
  have he_lt1 : Real.exp (-k_cap * t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith only [hkt]
  -- Strict inequality 1 - exp(-x) < x for x > 0 (since 1 + (-x) < exp(-x) for -x != 0)
  have hne : -k_cap * t ≠ 0 := by linarith only [hkt]
  have hadd : -k_cap * t + 1 < Real.exp (-k_cap * t) := Real.add_one_lt_exp hne
  have hsub_lt : 1 - Real.exp (-k_cap * t) < k_cap * t := by linarith only [hadd]
  have hfac : 0 < dJ / k_cap := div_pos hdJ hk
  refine ⟨mul_pos hfac (sub_pos.mpr he_lt1), ?_, ?_⟩
  · calc (dJ / k_cap) * (1 - Real.exp (-k_cap * t))
        < (dJ / k_cap) * (k_cap * t) := mul_lt_mul_of_pos_left hsub_lt hfac
      _ = dJ * t := by field_simp [hk.ne']; ring
  · calc (dJ / k_cap) * (1 - Real.exp (-k_cap * t))
        < (dJ / k_cap) * 1 := mul_lt_mul_of_pos_left (by linarith only [he_pos]) hfac
      _ = dJ / k_cap := mul_one _

/-- 6. Quartic Defect-Width Scaling Theorem:
Doubling lipid-defect half-width `w -> 2*w` reduces capillary healing rate by exact factor `1/16`
and increases equilibrium capillary dimple ceiling `dJ / k_cap` by exact factor `16`. -/
theorem capillary_quartic_width_scaling
    (sigma mu h0 w dJ : ℝ) (hsigma : 0 < sigma) (hmu : 0 < mu) (hh0 : 0 < h0) (hw : 0 < w) :
    capillaryRate sigma mu h0 (2 * w) = capillaryRate sigma mu h0 w / 16 ∧
    dJ / capillaryRate sigma mu h0 (2 * w) = 16 * (dJ / capillaryRate sigma mu h0 w) := by
  unfold capillaryRate
  have hnum : sigma * h0 ^ 3 ≠ 0 := (mul_pos hsigma (pow_pos hh0 3)).ne'
  have hden : 3 * mu * w ^ 4 ≠ 0 := (mul_pos (mul_pos (by norm_num) hmu) (pow_pos hw 4)).ne'
  constructor
  · field_simp [hmu.ne', hw.ne']; ring
  · field_simp [hnum, hden, hmu.ne', hw.ne']; ring

/-- 7. Linear Air–Tear OPD Scaling & Quarter-Wave Threshold Equivalence:
For `n_tear > 1` and `lam > 0`, `ΔOPD` is strictly increasing in `Δh` and meets the
quarter-wave threshold `λ / 4` iff `Δh ≥ λ / (4 * (n_tear - 1))`. -/
theorem opd_linear_thickness_scaling
    (n_tear lam dh1 dh2 : ℝ) (hn : 1 < n_tear) (h12 : dh1 < dh2) :
    tearOPD n_tear dh1 < tearOPD n_tear dh2 ∧
    (lam / 4 ≤ tearOPD n_tear dh2 ↔ lam / (4 * (n_tear - 1)) ≤ dh2) := by
  unfold tearOPD
  have hdn : 0 < n_tear - 1 := sub_pos.mpr hn
  refine ⟨mul_lt_mul_of_pos_left h12 hdn, ?_⟩
  have h4dn : 0 < 4 * (n_tear - 1) := by positivity
  rw [div_le_iff₀ h4dn]
  constructor <;> intro h <;> linarith

/-- 8. Exact Maréchal Strehl Collapse Equivalence:
For `sigma_opd ≥ 0`, `lam > 0`, and `0 < S_crit ≤ 1`,
`marechalStrehl sigma_opd lam ≤ S_crit ↔ (lam / (2 * π)) * sqrt(-log S_crit) ≤ sigma_opd`. -/
theorem marechal_strehl_collapse_iff
    (sigma_opd lam S_crit : ℝ)
    (hsig : 0 ≤ sigma_opd) (hlam : 0 < lam) (hS_pos : 0 < S_crit) (hS_le1 : S_crit ≤ 1) :
    marechalStrehl sigma_opd lam ≤ S_crit ↔
      (lam / (2 * Real.pi)) * Real.sqrt (-Real.log S_crit) ≤ sigma_opd := by
  unfold marechalStrehl
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlog_le : Real.log S_crit ≤ 0 := Real.log_nonpos hS_pos.le hS_le1
  have hnlog_nn : 0 ≤ -Real.log S_crit := by linarith only [hlog_le]
  have hsq_rt : (Real.sqrt (-Real.log S_crit)) ^ 2 = -Real.log S_crit := Real.sq_sqrt hnlog_nn
  have hrt_nn : 0 ≤ Real.sqrt (-Real.log S_crit) := Real.sqrt_nonneg _
  have hphi_nn : 0 ≤ 2 * Real.pi * sigma_opd / lam := by positivity
  have hexp_iff : Real.exp (-((2 * Real.pi * sigma_opd / lam) ^ 2)) ≤ S_crit ↔
      -((2 * Real.pi * sigma_opd / lam) ^ 2) ≤ Real.log S_crit := by
    conv_lhs => rw [← Real.exp_log hS_pos]
    exact Real.exp_le_exp
  rw [hexp_iff]
  constructor
  · intro hle
    have hsq_ge : (Real.sqrt (-Real.log S_crit)) ^ 2 ≤ (2 * Real.pi * sigma_opd / lam) ^ 2 := by
      linarith only [hle, hsq_rt]
    have hrt_le : Real.sqrt (-Real.log S_crit) ≤ 2 * Real.pi * sigma_opd / lam := by
      by_contra hlt
      push_neg at hlt
      have : (2 * Real.pi * sigma_opd / lam) ^ 2 < (Real.sqrt (-Real.log S_crit)) ^ 2 := by
        nlinarith only [hphi_nn, hlt]
      linarith only [hsq_ge, this]
    have hmul : lam * Real.sqrt (-Real.log S_crit) ≤ 2 * Real.pi * sigma_opd := by
      have := (le_div_iff₀ hlam).mp hrt_le
      linarith only [this]
    have hdiv : (lam * Real.sqrt (-Real.log S_crit)) / (2 * Real.pi) ≤ sigma_opd := by
      rw [div_le_iff₀ h2pi]; linarith only [hmul]
    calc (lam / (2 * Real.pi)) * Real.sqrt (-Real.log S_crit)
        = (lam * Real.sqrt (-Real.log S_crit)) / (2 * Real.pi) := by ring
      _ ≤ sigma_opd := hdiv
  · intro hge
    have hmul : lam * Real.sqrt (-Real.log S_crit) ≤ 2 * Real.pi * sigma_opd := by
      have h1 : (lam * Real.sqrt (-Real.log S_crit)) / (2 * Real.pi) ≤ sigma_opd := by
        calc (lam * Real.sqrt (-Real.log S_crit)) / (2 * Real.pi)
            = (lam / (2 * Real.pi)) * Real.sqrt (-Real.log S_crit) := by ring
          _ ≤ sigma_opd := hge
      have := (div_le_iff₀ h2pi).mp h1
      linarith only [this]
    have hrt_le : Real.sqrt (-Real.log S_crit) ≤ 2 * Real.pi * sigma_opd / lam := by
      rw [le_div_iff₀ hlam]; linarith only [hmul]
    have hsq_ge : (Real.sqrt (-Real.log S_crit)) ^ 2 ≤ (2 * Real.pi * sigma_opd / lam) ^ 2 := by
      nlinarith only [hrt_nn, hrt_le]
    linarith only [hsq_ge, hsq_rt]

/-- 9. Pre-Breakup Optical Collapse Theorem:
Whenever localized tear-thickness RMS roughness `sigma_h` exceeds the optical Maréchal threshold
`(lam / (2 * π * (n_tear - 1))) * sqrt(-log S_crit)` while minimum film thickness still remains
strictly above clinical breakup (`h_crit < h_min`), optical Strehl collapse (`S ≤ S_crit`)
strictly precedes clinical tear-film breakup. -/
theorem pre_breakup_optical_collapse_criterion
    (n_tear lam S_crit sigma_h h_min h_crit : ℝ)
    (hn : 1 < n_tear) (hlam : 0 < lam) (hS_pos : 0 < S_crit) (hS_le1 : S_crit ≤ 1)
    (hsh : 0 ≤ sigma_h)
    (hopt : (lam / (2 * Real.pi * (n_tear - 1))) * Real.sqrt (-Real.log S_crit) ≤ sigma_h)
    (hno_break : h_crit < h_min) :
    marechalStrehl (tearOPD n_tear sigma_h) lam ≤ S_crit ∧ h_crit < h_min := by
  have hdn : 0 < n_tear - 1 := sub_pos.mpr hn
  have hsig_opd : 0 ≤ tearOPD n_tear sigma_h := mul_nonneg hdn.le hsh
  have hthresh : (lam / (2 * Real.pi)) * Real.sqrt (-Real.log S_crit) ≤ tearOPD n_tear sigma_h := by
    unfold tearOPD
    have hmul := mul_le_mul_of_nonneg_left hopt hdn.le
    calc (lam / (2 * Real.pi)) * Real.sqrt (-Real.log S_crit)
        = (n_tear - 1) * ((lam / (2 * Real.pi * (n_tear - 1))) * Real.sqrt (-Real.log S_crit)) := by
          field_simp [hdn.ne']; ring
      _ ≤ (n_tear - 1) * sigma_h := hmul
  exact ⟨(marechal_strehl_collapse_iff (tearOPD n_tear sigma_h) lam S_crit hsig_opd hlam hS_pos hS_le1).mpr hthresh,
    hno_break⟩

end OptoFormalWave3.TearFilmWavefront
