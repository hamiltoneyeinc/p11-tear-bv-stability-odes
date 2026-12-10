import Mathlib
import Static
import Dyn
noncomputable section
namespace LeanStaticComposition
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
@[ext] structure O0 where
  c0 : ℝ
  c1 : ℝ
@[ext] structure O1 where
  c0 : ℝ
  c1 : ℝ
@[ext] structure O2 where
  c0 : ℝ
  c1 : ℝ
def ValidParameters (p : O0) : Prop := (p.c0 ≥ (1e-07 : ℝ)) ∧ (p.c0 ≤ (1e-06 : ℝ)) ∧ (p.c1 ≥ (0.05 : ℝ)) ∧ (p.c1 ≤ (5.0 : ℝ)) ∧ (p.c0 > (0 : ℝ)) ∧ (p.c1 > (0 : ℝ))
def ValidO1 (p : O0) (x : O1) : Prop := (x.c0 > (-(1e-06 : ℝ))) ∧ (x.c0 < (1e-05 : ℝ)) ∧ (x.c1 > (0.05 : ℝ)) ∧ (x.c1 < (0.95 : ℝ))
def ValidO2 (p : O0) (x : O2) : Prop := (x.c0 > (0.05 : ℝ)) ∧ (x.c0 < (0.95 : ℝ)) ∧ (x.c1 > (-(6e-06 : ℝ))) ∧ (x.c1 < (5e-05 : ℝ))
def map_0 (p : O0) (x : O1) : O2 := ⟨x.c1, ((p.c1 * x.c0) - (p.c0 * x.c1))⟩
def map_1 (p : O0) (x : O1) : O2 := ⟨x.c1, ((p.c1 * x.c0) - (p.c0 * x.c1))⟩
def Candidate (p : O0) (x : O1) : O2 := (map_0 p x)
def FrozenReference (p : O0) (x : O1) : O2 := ⟨x.c1, ((p.c1 * x.c0) - (p.c0 * x.c1))⟩
theorem defined_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ValidO2 p (map_0 p x) := by
  simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx ⊢
  norm_num at hp hx
  rcases hp with ⟨hdJ_lo, hdJ_hi, hk_lo, hk_hi, _, _⟩
  rcases hx with ⟨ha_lo, ha_hi, hq_lo, hq_hi⟩
  have hka_lo : (-(5 / 1000000 : ℝ)) < p.c1 * x.c0 := by nlinarith only [hk_lo, hk_hi, ha_lo]
  have hka_hi : p.c1 * x.c0 < (5 / 100000 : ℝ) := by nlinarith only [hk_lo, hk_hi, ha_hi]
  have hdq_lo : (0 : ℝ) < p.c0 * x.c1 := by nlinarith only [hdJ_lo, hq_lo]
  have hdq_hi : p.c0 * x.c1 < (1 / 1000000 : ℝ) := by nlinarith only [hdJ_lo, hdJ_hi, hq_lo, hq_hi]
  exact ⟨by norm_num; linarith only [hq_lo], by norm_num; linarith only [hq_hi], by norm_num; linarith only [hka_lo, hdq_hi], by norm_num; linarith only [hka_hi, hdq_lo]⟩
theorem defined_map_1 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem preserves_map_1 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : ValidO2 p (map_1 p x) := by
  simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx ⊢
  norm_num at hp hx
  rcases hp with ⟨hdJ_lo, hdJ_hi, hk_lo, hk_hi, _, _⟩
  rcases hx with ⟨ha_lo, ha_hi, hq_lo, hq_hi⟩
  have hka_lo : (-(5 / 1000000 : ℝ)) < p.c1 * x.c0 := by nlinarith only [hk_lo, hk_hi, ha_lo]
  have hka_hi : p.c1 * x.c0 < (5 / 100000 : ℝ) := by nlinarith only [hk_lo, hk_hi, ha_hi]
  have hdq_lo : (0 : ℝ) < p.c0 * x.c1 := by nlinarith only [hdJ_lo, hq_lo]
  have hdq_hi : p.c0 * x.c1 < (1 / 1000000 : ℝ) := by nlinarith only [hdJ_lo, hdJ_hi, hq_lo, hq_hi]
  exact ⟨by norm_num; linarith only [hq_lo], by norm_num; linarith only [hq_hi], by norm_num; linarith only [hka_lo, hdq_hi], by norm_num; linarith only [hka_hi, hdq_lo]⟩
theorem defined_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_field_0 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_field_1 (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_field_2 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem defined_field_3 (p : O0) (x : O2) (hp : ValidParameters p) (hx : ValidO2 p x) : True := by
  set_option maxHeartbeats 100000 in
    simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1] at hp hx
    rcases hp with ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩
    rcases hx with ⟨hx0, hx1, hx2, hx3⟩
    try simp only [ValidParameters, ValidO1, ValidO2, map_0, map_1]
    all_goals repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | positivity
      | (norm_num at *; done)
      | (ring; done)
      | (field_simp; ring; done)
      | linarith
      | nlinarith
      | (simp only [sub_pos, Real.exp_lt_exp, neg_lt_neg_iff]; linarith)
      | (simp only [gt_iff_lt, ge_iff_le, div_mul_eq_mul_div]; first | (apply (lt_div_iff (by positivity)).2; nlinarith) | (apply (div_lt_iff (by positivity)).2; nlinarith) | (cancel_denoms; nlinarith))
      | aesop (rule_sets := [Bound, -default]) (config := { enableSimp := false, maxRuleHeartbeats := 10000 })
theorem nonempty_O1 : ∃ p : O0, ∃ x : O1, ValidParameters p ∧ ValidO1 p x := by
  refine ⟨⟨12 / 25000000, 1 / 2⟩, ⟨0, 4 / 5⟩, ?_⟩
  norm_num [ValidParameters, ValidO1]
theorem nonempty_O2 : ∃ p : O0, ∃ x : O2, ValidParameters p ∧ ValidO2 p x := by
  set_option maxHeartbeats 100000 in
    obtain ⟨p, x, hp, hx⟩ := nonempty_O1
    exact ⟨p, map_0 p x, hp, preserves_map_0 p x hp hx⟩
theorem units_0 : ((0 : Fin 6 → ℚ)) = ((0 : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_1 : ((((0 : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_2 : ((((0 : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_3 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) = ((((0 : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_4 : ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + (0 : Fin 6 → ℚ))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_5 : ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) = ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ)) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_6 : ((((0 : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) + ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)))) = ((((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ)) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem units_7 : (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) = (((![1, 0, 0, 0, 0, 0] : Fin 6 → ℚ) - (![0, 0, 1, 0, 0, 0] : Fin 6 → ℚ))) := by
  set_option maxHeartbeats 100000 in
    ext i
    fin_cases i <;> norm_num
theorem candidate_equals_reference (p : O0) (x : O1) (hp : ValidParameters p) (hx : ValidO1 p x) : Candidate p x = FrozenReference p x := by
  rfl
end LeanStaticComposition



set_option maxHeartbeats 1000000
noncomputable section
namespace Generated
open FormalGen

abbrev obj0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : DynObjC where
  n := 2
  m := 0
  f := fun x e => (fun j => match j.val with | 0 => ((p0 * (x 1)) - (p1 * (x 0))) | _ => (((0 : ℝ) * p1) * (x 1)))
  dom := fun x => ((-1 / 1000000 : ℝ) < x 0 ∧ x 0 < (1 / 100000 : ℝ)) ∧ ((1 / 20 : ℝ) < x 1 ∧ x 1 < (19 / 20 : ℝ))

abbrev obj1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : DynObjC where
  n := 2
  m := 0
  f := fun x e => (fun j => match j.val with | 0 => (((0 : ℝ) * p1) * (x 0)) | _ => ((-p1) * (x 1)))
  dom := fun x => ((1 / 20 : ℝ) < x 0 ∧ x 0 < (19 / 20 : ℝ)) ∧ ((-3 / 500000 : ℝ) < x 1 ∧ x 1 < (1 / 20000 : ℝ))

def alpha0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : Fin 2 → ℝ := (fun j => match j.val with | 0 => (x 1) | _ => ((p1 * (x 0)) - (p0 * (x 1))))

def env0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 0 → ℝ) : Fin 0 → ℝ := Fin.elim0

theorem maps0_0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) :
    ((1 / 20 : ℝ) < (x 1) ∧ (x 1) < (19 / 20 : ℝ)) := by
  exact hd.2

theorem maps0_1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) :
    ((-3 / 500000 : ℝ) < ((p1 * (x 0)) - (p0 * (x 1))) ∧ ((p1 * (x 0)) - (p0 * (x 1))) < (1 / 20000 : ℝ)) := by
  rcases hd with ⟨⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩
  (try have hz0 : 0 < x 0 := lt_of_le_of_lt (by positivity) hl0)
  (try have hz1 : 0 < x 1 := lt_of_le_of_lt (by positivity) hl1)
  have hpp0l := hpp0.1; have hpp0u := hpp0.2
  have hpp1l := hpp1.1; have hpp1u := hpp1.2
  constructor <;> first | trivial | (first | assumption | positivity | linarith only [hl0, hu0, hl1, hu1, hpp0l, hpp0u, hpp1l, hpp1u, hposp0, hposp1] | nlinarith only [hl0, hu0, hl1, hu1, hpp0l, hpp0u, hpp1l, hpp1u, hposp0, hposp1])


namespace Edge0
theorem sim_0 (x0 x1 : ℝ → ℝ) (x2 x3 : ℝ) (t : ℝ)
    (hx1 : HasDerivAt x1 (0 : ℝ) t)
    : HasDerivAt (fun r => (x1 r)) (0 : ℝ) t := by
  exact hx1
  all_goals try (simp only [← add_mul, mul_inv_rev]; ring)

theorem sim_1 (x0 x1 : ℝ → ℝ) (x2 x3 : ℝ) (t : ℝ)
    (hx0 : HasDerivAt x0 ((x2 * (x1 t)) + ((-1 : ℝ) * (x0 t) * x3)) t)
    (hx1 : HasDerivAt x1 (0 : ℝ) t)
    : HasDerivAt (fun r => (((x0 r) * x3) + ((-1 : ℝ) * x2 * (x1 r)))) ((-1 : ℝ) * x3 * (((x0 t) * x3) + ((-1 : ℝ) * x2 * (x1 t)))) t := by
  convert ((hx0.mul (hasDerivAt_const t x3)).add (((hasDerivAt_const t (-1 : ℝ)).mul (hasDerivAt_const t x2)).mul hx1)) using 1 <;> first | (ring; done) | (simp only [neg_mul, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, ← sub_eq_add_neg] at *; field_simp [Real.pi_ne_zero] <;> ring; done) | (ring_nf; simp only [Real.cos_sq'] <;> ring <;> done)
  all_goals try (simp only [← add_mul, mul_inv_rev]; ring)

end Edge0

def lin0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi (fun j => match j.val with | 0 => ((1 : ℝ)) • (ContinuousLinearMap.proj 1) | _ => (p1) • (ContinuousLinearMap.proj 0) + (((-1 : ℝ) * p0)) • (ContinuousLinearMap.proj 1))

theorem apply0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (z : Fin 2 → ℝ) : (lin0 p0 p1 hpp0 hpp1 hposp0 hposp1) z + (fun j => match j.val with | 0 => (0 : ℝ) | _ => (0 : ℝ)) = (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) z := by
  funext j
  fin_cases j <;> simp [lin0, alpha0] <;> first | (left; trivial) | ring
theorem deriv0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : HasFDerivAt (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) (lin0 p0 p1 hpp0 hpp1 hposp0 hposp1) x := by
  have he : (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) = (fun z => (lin0 p0 p1 hpp0 hpp1 hposp0 hposp1) z + (fun j => match j.val with | 0 => (0 : ℝ) | _ => (0 : ℝ))) := by funext z; exact ((apply0 p0 p1 hpp0 hpp1 hposp0 hposp1) z).symm
  rw [he]; exact (lin0 p0 p1 hpp0 hpp1 hposp0 hposp1).hasFDerivAt.add_const _

theorem trajectory0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : ∀ (x : ℝ → Fin 2 → ℝ) (e : ℝ → Fin 0 → ℝ) (t : ℝ),
    (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom (x t) → HasDerivAt x ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f (x t) (e t)) t →
    HasDerivAt (fun r => (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) (x r)) ((obj1 p0 p1 hpp0 hpp1 hposp0 hposp1).f ((alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) (x t)) ((env0 p0 p1 hpp0 hpp1 hposp0 hposp1) (e t))) t := by
  intro x e t hxdom h
  have hx0 : HasDerivAt (fun r => x r 0) ((p0 * (x t 1)) + ((-1 : ℝ) * (x t 0) * p1)) t := by
    convert hasDerivAt_pi.mp h 0 using 1 <;> simp [obj0] <;> ring
  have hx1 : HasDerivAt (fun r => x r 1) (0 : ℝ) t := by
    convert hasDerivAt_pi.mp h 1 using 1 <;> simp [obj0]
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert Edge0.sim_0 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx1 using 1
    simp only [alpha0, env0, obj1]; ring
  · convert Edge0.sim_1 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx0 hx1 using 1
    · funext r; simp only [alpha0, env0, obj1]; ring
    · simp only [alpha0, env0, obj1]; ring
theorem commutes0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) (e : Fin 0 → ℝ) :
    ((lin0 p0 p1 hpp0 hpp1 hposp0 hposp1)) ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e) = (obj1 p0 p1 hpp0 hpp1 hposp0 hposp1).f ((alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) x) ((env0 p0 p1 hpp0 hpp1 hposp0 hposp1) e) := by
  let y : ℝ → Fin 2 → ℝ := fun r => x + r • (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e
  have hy : y 0 = x := by simp [y]
  have h : HasDerivAt y ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e) 0 := by
    simpa [y] using (hasDerivAt_const 0 x).add ((hasDerivAt_id (0 : ℝ)).smul_const ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e))
  have hs := (trajectory0 p0 p1 hpp0 hpp1 hposp0 hposp1) y (fun _ => e) 0 (by simpa only [hy] using hd) (by simpa only [hy] using h)
  have hD : HasFDerivAt (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) ((lin0 p0 p1 hpp0 hpp1 hposp0 hposp1)) (y 0) := by simpa only [hy] using ((fun x _ => (deriv0 p0 p1 hpp0 hpp1 hposp0 hposp1) x) x hd)
  simpa only [hy] using (hD.comp_hasDerivAt 0 h).unique hs

def m0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : DynMorC (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1) (obj1 p0 p1 hpp0 hpp1 hposp0 hposp1) :=
  DynMorC.ofDerivOn (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) (env0 p0 p1 hpp0 hpp1 hposp0 hposp1) (fun _ => (lin0 p0 p1 hpp0 hpp1 hposp0 hposp1)) (fun x _ => (deriv0 p0 p1 hpp0 hpp1 hposp0 hposp1) x) (fun x hd => ⟨(maps0_0 p0 p1 hpp0 hpp1 hposp0 hposp1) x hd, (maps0_1 p0 p1 hpp0 hpp1 hposp0 hposp1) x hd⟩) (commutes0 p0 p1 hpp0 hpp1 hposp0 hposp1)

theorem m_alpha0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : (m0 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha x = (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) x := rfl
theorem m_env0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 0 → ℝ) : (m0 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha_env x = (env0 p0 p1 hpp0 hpp1 hposp0 hposp1) x := rfl

def alpha1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : Fin 2 → ℝ := (fun j => match j.val with | 0 => (x 1) | _ => ((p1 * (x 0)) - (p0 * (x 1))))

def env1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 0 → ℝ) : Fin 0 → ℝ := Fin.elim0

theorem maps1_0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) :
    ((1 / 20 : ℝ) < (x 1) ∧ (x 1) < (19 / 20 : ℝ)) := by
  exact hd.2

theorem maps1_1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) :
    ((-3 / 500000 : ℝ) < ((p1 * (x 0)) - (p0 * (x 1))) ∧ ((p1 * (x 0)) - (p0 * (x 1))) < (1 / 20000 : ℝ)) := by
  rcases hd with ⟨⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩
  (try have hz0 : 0 < x 0 := lt_of_le_of_lt (by positivity) hl0)
  (try have hz1 : 0 < x 1 := lt_of_le_of_lt (by positivity) hl1)
  have hpp0l := hpp0.1; have hpp0u := hpp0.2
  have hpp1l := hpp1.1; have hpp1u := hpp1.2
  constructor <;> first | trivial | (first | assumption | positivity | linarith only [hl0, hu0, hl1, hu1, hpp0l, hpp0u, hpp1l, hpp1u, hposp0, hposp1] | nlinarith only [hl0, hu0, hl1, hu1, hpp0l, hpp0u, hpp1l, hpp1u, hposp0, hposp1])


namespace Edge1
theorem sim_0 (x0 x1 : ℝ → ℝ) (x2 x3 : ℝ) (t : ℝ)
    (hx1 : HasDerivAt x1 (0 : ℝ) t)
    : HasDerivAt (fun r => (x1 r)) (0 : ℝ) t := by
  exact hx1
  all_goals try (simp only [← add_mul, mul_inv_rev]; ring)

theorem sim_1 (x0 x1 : ℝ → ℝ) (x2 x3 : ℝ) (t : ℝ)
    (hx0 : HasDerivAt x0 ((x2 * (x1 t)) + ((-1 : ℝ) * (x0 t) * x3)) t)
    (hx1 : HasDerivAt x1 (0 : ℝ) t)
    : HasDerivAt (fun r => (((x0 r) * x3) + ((-1 : ℝ) * x2 * (x1 r)))) ((-1 : ℝ) * x3 * (((x0 t) * x3) + ((-1 : ℝ) * x2 * (x1 t)))) t := by
  convert ((hx0.mul (hasDerivAt_const t x3)).add (((hasDerivAt_const t (-1 : ℝ)).mul (hasDerivAt_const t x2)).mul hx1)) using 1 <;> first | (ring; done) | (simp only [neg_mul, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, ← sub_eq_add_neg] at *; field_simp [Real.pi_ne_zero] <;> ring; done) | (ring_nf; simp only [Real.cos_sq'] <;> ring <;> done)
  all_goals try (simp only [← add_mul, mul_inv_rev]; ring)

end Edge1

def lin1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi (fun j => match j.val with | 0 => ((1 : ℝ)) • (ContinuousLinearMap.proj 1) | _ => (p1) • (ContinuousLinearMap.proj 0) + (((-1 : ℝ) * p0)) • (ContinuousLinearMap.proj 1))

theorem apply1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (z : Fin 2 → ℝ) : (lin1 p0 p1 hpp0 hpp1 hposp0 hposp1) z + (fun j => match j.val with | 0 => (0 : ℝ) | _ => (0 : ℝ)) = (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) z := by
  funext j
  fin_cases j <;> simp [lin1, alpha1] <;> first | (left; trivial) | ring
theorem deriv1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : HasFDerivAt (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) (lin1 p0 p1 hpp0 hpp1 hposp0 hposp1) x := by
  have he : (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) = (fun z => (lin1 p0 p1 hpp0 hpp1 hposp0 hposp1) z + (fun j => match j.val with | 0 => (0 : ℝ) | _ => (0 : ℝ))) := by funext z; exact ((apply1 p0 p1 hpp0 hpp1 hposp0 hposp1) z).symm
  rw [he]; exact (lin1 p0 p1 hpp0 hpp1 hposp0 hposp1).hasFDerivAt.add_const _

theorem trajectory1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : ∀ (x : ℝ → Fin 2 → ℝ) (e : ℝ → Fin 0 → ℝ) (t : ℝ),
    (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom (x t) → HasDerivAt x ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f (x t) (e t)) t →
    HasDerivAt (fun r => (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) (x r)) ((obj1 p0 p1 hpp0 hpp1 hposp0 hposp1).f ((alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) (x t)) ((env1 p0 p1 hpp0 hpp1 hposp0 hposp1) (e t))) t := by
  intro x e t hxdom h
  have hx0 : HasDerivAt (fun r => x r 0) ((p0 * (x t 1)) + ((-1 : ℝ) * (x t 0) * p1)) t := by
    convert hasDerivAt_pi.mp h 0 using 1 <;> simp [obj0] <;> ring
  have hx1 : HasDerivAt (fun r => x r 1) (0 : ℝ) t := by
    convert hasDerivAt_pi.mp h 1 using 1 <;> simp [obj0]
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert Edge1.sim_0 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx1 using 1
    simp only [alpha1, env1, obj1]; ring
  · convert Edge1.sim_1 (fun r => x r 0) (fun r => x r 1) p0 p1 t hx0 hx1 using 1
    · funext r; simp only [alpha1, env1, obj1]; ring
    · simp only [alpha1, env1, obj1]; ring
theorem commutes1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) (hd : (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).dom x) (e : Fin 0 → ℝ) :
    ((lin1 p0 p1 hpp0 hpp1 hposp0 hposp1)) ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e) = (obj1 p0 p1 hpp0 hpp1 hposp0 hposp1).f ((alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) x) ((env1 p0 p1 hpp0 hpp1 hposp0 hposp1) e) := by
  let y : ℝ → Fin 2 → ℝ := fun r => x + r • (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e
  have hy : y 0 = x := by simp [y]
  have h : HasDerivAt y ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e) 0 := by
    simpa [y] using (hasDerivAt_const 0 x).add ((hasDerivAt_id (0 : ℝ)).smul_const ((obj0 p0 p1 hpp0 hpp1 hposp0 hposp1).f x e))
  have hs := (trajectory1 p0 p1 hpp0 hpp1 hposp0 hposp1) y (fun _ => e) 0 (by simpa only [hy] using hd) (by simpa only [hy] using h)
  have hD : HasFDerivAt (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) ((lin1 p0 p1 hpp0 hpp1 hposp0 hposp1)) (y 0) := by simpa only [hy] using ((fun x _ => (deriv1 p0 p1 hpp0 hpp1 hposp0 hposp1) x) x hd)
  simpa only [hy] using (hD.comp_hasDerivAt 0 h).unique hs

def m1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : DynMorC (obj0 p0 p1 hpp0 hpp1 hposp0 hposp1) (obj1 p0 p1 hpp0 hpp1 hposp0 hposp1) :=
  DynMorC.ofDerivOn (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) (env1 p0 p1 hpp0 hpp1 hposp0 hposp1) (fun _ => (lin1 p0 p1 hpp0 hpp1 hposp0 hposp1)) (fun x _ => (deriv1 p0 p1 hpp0 hpp1 hposp0 hposp1) x) (fun x hd => ⟨(maps1_0 p0 p1 hpp0 hpp1 hposp0 hposp1) x hd, (maps1_1 p0 p1 hpp0 hpp1 hposp0 hposp1) x hd⟩) (commutes1 p0 p1 hpp0 hpp1 hposp0 hposp1)

theorem m_alpha1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : (m1 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha x = (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) x := rfl
theorem m_env1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 0 → ℝ) : (m1 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha_env x = (env1 p0 p1 hpp0 hpp1 hposp0 hposp1) x := rfl

def child (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) := (m0 p0 p1 hpp0 hpp1 hposp0 hposp1)

theorem route_0_1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) :
    (alpha0 p0 p1 hpp0 hpp1 hposp0 hposp1) (x) = (alpha1 p0 p1 hpp0 hpp1 hposp0 hposp1) (x) := by
  funext j
  fin_cases j <;> simp [alpha0, alpha1] <;> ring

def route_0_1_left (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) := (m0 p0 p1 hpp0 hpp1 hposp0 hposp1)

def route_0_1_right (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) := (m1 p0 p1 hpp0 hpp1 hposp0 hposp1)

theorem route_0_1_morphism (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) : (route_0_1_left p0 p1 hpp0 hpp1 hposp0 hposp1) = (route_0_1_right p0 p1 hpp0 hpp1 hposp0 hposp1) := by
  apply DynMorC.ext
  · funext x
    change (m0 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha (x) = (m1 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha (x)
    simpa only [m_alpha0, m_alpha1] using (route_0_1 p0 p1 hpp0 hpp1 hposp0 hposp1) x 
  · funext x
    change (m0 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha_env (x) = (m1 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha_env (x)
    funext j
    fin_cases j <;> simp [m_env0, m_env1, env0, env1] <;> ring

def readout0 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  (fun j => match j.val with  | _ => (x 0))

def readout1 (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  (fun j => match j.val with  | _ => (x 1))

theorem readout0_composition (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) :
    (readout0 p0 p1 hpp0 hpp1 hposp0 hposp1) (x) = (fun j => match j.val with  | _ => (x 0)) := by
  funext j; fin_cases j <;> simp [readout0] <;> first | (ring; done) | (left; ring; done) | (field_simp [ne_of_gt hposp0, ne_of_gt hposp1] <;> ring <;> simp)

theorem readout1_composition (p0 p1 : ℝ) (hpp0 : (1 / 10000000 : ℝ) ≤ p0 ∧ p0 ≤ (1 / 1000000 : ℝ)) (hpp1 : (1 / 20 : ℝ) ≤ p1 ∧ p1 ≤ (5 : ℝ)) (hposp0 : 0 < p0) (hposp1 : 0 < p1) (x : Fin 2 → ℝ) :
    (readout1 p0 p1 hpp0 hpp1 hposp0 hposp1) ((m0 p0 p1 hpp0 hpp1 hposp0 hposp1).alpha (x)) = (fun j => match j.val with  | _ => (((x 0) * p1) + ((-1 : ℝ) * p0 * (x 1)))) := by
  funext j; fin_cases j <;> simp [readout1, m_alpha0, alpha0, m_env0, env0] <;> first | (ring; done) | (left; ring; done) | (field_simp [ne_of_gt hposp0, ne_of_gt hposp1] <;> ring <;> simp)

end Generated

namespace LeanStaticComposition
open CategoryTheory
set_option maxHeartbeats 4000000
abbrev Parameters := {p : O0 // ValidParameters p}
theorem identity_O1 (p : O0) (x : O1) (hx : ValidO1 p x) : ValidO1 p (id x) := hx
def family_O1 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O1 // ValidO1 p.val x})
theorem identity_O2 (p : O0) (x : O2) (hx : ValidO2 p x) : ValidO2 p (id x) := hx
def family_O2 : FormalGen.StaticFamily Parameters := FormalGen.StaticFamily.ofFamily (fun p => {x : O2 // ValidO2 p.val x})
def admissible_map_0 (p : O0) (hp : ValidParameters p) : {x : O1 // ValidO1 p x} → {y : O2 // ValidO2 p y} := fun x => ⟨map_0 p x.val, preserves_map_0 p x.val hp x.property⟩
theorem left_identity_map_0 (p : O0) (hp : ValidParameters p) : (admissible_map_0 p hp) ∘ id = admissible_map_0 p hp := rfl
theorem right_identity_map_0 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_0 p hp) = admissible_map_0 p hp := rfl
def family_map_0 : family_O1 ⟶ family_O2 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_0 p.val p.property)
theorem family_map_0_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (family_map_0.app ⟨p⟩ x).val = map_0 p.val x.val := rfl
def admissible_map_1 (p : O0) (hp : ValidParameters p) : {x : O1 // ValidO1 p x} → {y : O2 // ValidO2 p y} := fun x => ⟨map_1 p x.val, preserves_map_1 p x.val hp x.property⟩
theorem left_identity_map_1 (p : O0) (hp : ValidParameters p) : (admissible_map_1 p hp) ∘ id = admissible_map_1 p hp := rfl
theorem right_identity_map_1 (p : O0) (hp : ValidParameters p) : id ∘ (admissible_map_1 p hp) = admissible_map_1 p hp := rfl
def family_map_1 : family_O1 ⟶ family_O2 := FormalGen.StaticFamily.ofMap (fun p => admissible_map_1 p.val p.property)
theorem family_map_1_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (family_map_1.app ⟨p⟩ x).val = map_1 p.val x.val := rfl
def candidate_family : family_O1 ⟶ family_O2 := family_map_0
theorem candidate_family_value (p : Parameters) (x : {x : O1 // ValidO1 p.val x}) : (candidate_family.app ⟨p⟩ x).val = Candidate p.val x.val := by
  simp only [candidate_family, NatTrans.comp_app, types_comp_apply, family_map_0_value, family_map_1_value, Candidate]
def reference_family : family_O1 ⟶ family_O2 := FormalGen.StaticFamily.ofMap (fun p x => ⟨FrozenReference p.val x.val, by
  rw [← candidate_equals_reference p.val x.val p.property x.property]
  rw [← candidate_family_value p x]
  exact (candidate_family.app ⟨p⟩ x).property⟩)
theorem family_commutes : candidate_family = reference_family := by
  apply NatTrans.ext
  funext p x
  apply Subtype.ext
  change (candidate_family.app ⟨p.as⟩ x).val = FrozenReference p.as.val x.val
  rw [candidate_family_value]
  exact candidate_equals_reference p.as.val x.val p.as.property x.property
theorem composition_associative {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) : (h ∘ g) ∘ f = h ∘ (g ∘ f) := rfl
end LeanStaticComposition

#print axioms LeanStaticComposition.ValidParameters
#print axioms LeanStaticComposition.ValidO1
#print axioms LeanStaticComposition.ValidO2
#print axioms LeanStaticComposition.map_0
#print axioms LeanStaticComposition.map_1
#print axioms LeanStaticComposition.Candidate
#print axioms LeanStaticComposition.FrozenReference
#print axioms LeanStaticComposition.defined_map_0
#print axioms LeanStaticComposition.preserves_map_0
#print axioms LeanStaticComposition.defined_map_1
#print axioms LeanStaticComposition.preserves_map_1
#print axioms LeanStaticComposition.defined_reference
#print axioms LeanStaticComposition.defined_field_0
#print axioms LeanStaticComposition.defined_field_1
#print axioms LeanStaticComposition.defined_field_2
#print axioms LeanStaticComposition.defined_field_3
#print axioms LeanStaticComposition.nonempty_O1
#print axioms LeanStaticComposition.nonempty_O2
#print axioms LeanStaticComposition.units_0
#print axioms LeanStaticComposition.units_1
#print axioms LeanStaticComposition.units_2
#print axioms LeanStaticComposition.units_3
#print axioms LeanStaticComposition.units_4
#print axioms LeanStaticComposition.units_5
#print axioms LeanStaticComposition.units_6
#print axioms LeanStaticComposition.units_7
#print axioms LeanStaticComposition.candidate_equals_reference
#print axioms Generated.obj0
#print axioms Generated.obj1
#print axioms Generated.alpha0
#print axioms Generated.env0
#print axioms Generated.maps0_0
#print axioms Generated.maps0_1
#print axioms Generated.Edge0.sim_0
#print axioms Generated.Edge0.sim_1
#print axioms Generated.lin0
#print axioms Generated.apply0
#print axioms Generated.deriv0
#print axioms Generated.trajectory0
#print axioms Generated.commutes0
#print axioms Generated.m0
#print axioms Generated.m_alpha0
#print axioms Generated.m_env0
#print axioms Generated.alpha1
#print axioms Generated.env1
#print axioms Generated.maps1_0
#print axioms Generated.maps1_1
#print axioms Generated.Edge1.sim_0
#print axioms Generated.Edge1.sim_1
#print axioms Generated.lin1
#print axioms Generated.apply1
#print axioms Generated.deriv1
#print axioms Generated.trajectory1
#print axioms Generated.commutes1
#print axioms Generated.m1
#print axioms Generated.m_alpha1
#print axioms Generated.m_env1
#print axioms Generated.child
#print axioms Generated.route_0_1
#print axioms Generated.route_0_1_left
#print axioms Generated.route_0_1_right
#print axioms Generated.route_0_1_morphism
#print axioms Generated.readout0
#print axioms Generated.readout1
#print axioms Generated.readout0_composition
#print axioms Generated.readout1_composition
#print axioms LeanStaticComposition.Parameters
#print axioms LeanStaticComposition.identity_O1
#print axioms LeanStaticComposition.family_O1
#print axioms LeanStaticComposition.identity_O2
#print axioms LeanStaticComposition.family_O2
#print axioms LeanStaticComposition.admissible_map_0
#print axioms LeanStaticComposition.left_identity_map_0
#print axioms LeanStaticComposition.right_identity_map_0
#print axioms LeanStaticComposition.family_map_0
#print axioms LeanStaticComposition.family_map_0_value
#print axioms LeanStaticComposition.admissible_map_1
#print axioms LeanStaticComposition.left_identity_map_1
#print axioms LeanStaticComposition.right_identity_map_1
#print axioms LeanStaticComposition.family_map_1
#print axioms LeanStaticComposition.family_map_1_value
#print axioms LeanStaticComposition.candidate_family
#print axioms LeanStaticComposition.candidate_family_value
#print axioms LeanStaticComposition.reference_family
#print axioms LeanStaticComposition.family_commutes
#print axioms LeanStaticComposition.composition_associative
#print axioms FormalGen.dynamicCategory
#print axioms FormalGen.dynamic_identity
#print axioms FormalGen.dynamic_associative
#print axioms FormalGen.DynMorC.sim
#print axioms FormalGen.DynMorC.tensor_id
#print axioms FormalGen.DynMorC.interchange
#print axioms FormalGen.StaticFamily.ofMap_id
#print axioms FormalGen.StaticFamily.ofMap_comp
#print axioms FormalGen.StaticFamily.ofMap_eq
#print axioms FormalGen.StaticFamily.product_fiber
#print axioms FormalGen.StaticFamily.copy
#print axioms FormalGen.StaticFamily.discard
#print axioms FormalGen.StaticFamily.monoidal
#print axioms FormalGen.StaticFamily.symmetric
