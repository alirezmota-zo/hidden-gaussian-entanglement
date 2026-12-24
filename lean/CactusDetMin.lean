import CactusRotationInvariance

open scoped BigOperators
open Finset Matrix
namespace HiddenCactus
variable {ι : Type*} [Fintype ι] [AddCommGroup ι]
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def forestFactor (e : ι) (z : ℝ) (f : ι → Option Bool) : ℝ :=
  if isForest e f then (1-z)^(rootCount f) * z^(Fintype.card ι-rootCount f) else 0

omit [AddCommGroup ι] in
lemma root_complement_card (f : ι → Option Bool) :
    ((univ : Finset ι).filter (fun i => f i ≠ none)).card = Fintype.card ι-rootCount f := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i = none)
  change (univ.filter (fun i => f i = none)).card + (univ.filter (fun i => f i ≠ none)).card = Fintype.card ι at hc
  unfold rootCount
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hc)

lemma coefficient_product (p q : ι → ℝ) (z : ℝ) (f : ι → Option Bool) :
    (∏ i, patternCoeff p q z i (f i)) =
    (1-z)^(rootCount f) * z^(Fintype.card ι-rootCount f) * forestWeight p q f 0 := by
  classical
  unfold forestWeight
  have hprod : (∏ i, patternCoeff p q z i (f i)) =
      ∏ i, (if f i = none then 1-z else z) * (match f i with
        | none => (1:ℝ)
        | some true => p (i+0)
        | some false => q (i+0)) := by
    apply Finset.prod_congr rfl
    intro i hi
    cases hf : f i with
    | none => simp [patternCoeff]
    | some b => cases b <;> simp [patternCoeff]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  rw [root_complement_card]
  rfl

lemma forest_det_sum (e : ι) (p q : ι → ℝ) (z : ℝ)
    (hs : ∀ i, p i+q i=1) :
    (1-z • stochasticCycle e p q).det = ∑ f : ι → Option Bool, forestFactor e z f * forestWeight p q f 0 := by
  classical
  rw [actual_pattern_expansion e p q z hs]
  apply Finset.sum_congr rfl
  intro f hf
  rw [coefficient_product, actual_forest_det]
  by_cases h : isForest e f <;> simp [h, forestFactor]

lemma factor_rotate (e r : ι) (z : ℝ) (f : ι → Option Bool) :
    forestFactor e z (rotatePattern r f) = forestFactor e z f := by
  simp [forestFactor, forest_rotate, roots_rotate]

lemma uniform_normalized_weight (f : ι → Option Bool) :
    forestWeight (fun _ => 1/2) (fun _ => 1/2) f 0 / ((1/2:ℝ)^Fintype.card ι) = 2^rootCount f := by
  classical
  have hprod : forestWeight (fun _ => 1/2) (fun _ => 1/2) f 0 = (1/2:ℝ)^(Fintype.card ι-rootCount f) := by
    unfold forestWeight
    have h : (∏ i, match f i with | none => (1:ℝ) | some true => 1/2 | some false => 1/2) =
        ∏ i, if f i=none then (1:ℝ) else 1/2 := by
      apply Finset.prod_congr rfl
      intro i hi
      cases hf : f i with
      | none => simp
      | some b => cases b <;> simp
    change (∏ i, match f i with | none => (1:ℝ) | some true => 1/2 | some false => 1/2) = _
    rw [h, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul, root_complement_card]
  rw [hprod]
  have hr : rootCount f ≤ Fintype.card ι := by unfold rootCount; exact Finset.card_filter_le _ _
  have he : (1/2:ℝ)^Fintype.card ι = (1/2:ℝ)^(Fintype.card ι-rootCount f)*(1/2:ℝ)^rootCount f := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [he, div_mul_eq_div_div, div_self (by positivity), ← one_div_pow]
  norm_num

/-- Actual stochastic-cycle determinant normalized by its forward/backward transition product
is minimized by the uniform cycle. This includes any finite additive cyclic indexing. -/
theorem actual_normalized_det_min (e : ι) (p q : ι → ℝ) (z B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, p i + q i = 1)
    (hB : 0 < B) (hP : ∏ i, p i = B) (hQ : ∏ i, q i = B)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (1-z • stochasticCycle e (fun _ => 1/2) (fun _ => 1/2)).det / ((1/2:ℝ)^Fintype.card ι) ≤
    (1-z • stochasticCycle e p q).det / B := by
  classical
  let M : ℝ := Fintype.card ι
  have hM : 0 < M := by
    unfold M
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  rw [forest_det_sum e _ _ z (fun _ => by norm_num), forest_det_sum e p q z hs]
  simp_rw [Finset.sum_div, mul_div_assoc, uniform_normalized_weight]
  have hsum (r : ι) :
      ∑ f : ι → Option Bool, forestFactor e z f * (forestWeight p q f r / B) =
      ∑ f : ι → Option Bool, forestFactor e z f * (forestWeight p q f 0 / B) := by
    apply Fintype.sum_equiv (rotateEquiv r)
    intro f
    change _ = forestFactor e z (rotatePattern r f) * (forestWeight p q (rotatePattern r f) 0 / B)
    rw [factor_rotate, weight_rotate]
  calc
    _ ≤ ∑ f : ι → Option Bool, forestFactor e z f * ((∑ r, forestWeight p q f r / B)/M) := by
      apply Finset.sum_le_sum
      intro f hf
      apply mul_le_mul_of_nonneg_left (normalized_forest_average p q f B hp hq hs hB hP hQ)
      unfold forestFactor
      split <;> positivity
    _ = (∑ r, ∑ f : ι → Option Bool, forestFactor e z f * (forestWeight p q f r / B))/M := by
      simp_rw [← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_div, mul_div_assoc]
    _ = _ := by
      simp_rw [hsum]
      simp [M, Finset.sum_const, nsmul_eq_mul, ne_of_gt hM]


#print axioms actual_normalized_det_min
end HiddenCactus
