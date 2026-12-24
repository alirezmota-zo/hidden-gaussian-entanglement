import CactusOrbit

open scoped BigOperators
open Finset
namespace HiddenCactus

variable {ι : Type*} [Fintype ι] [AddGroup ι]

omit [AddGroup ι] in
lemma normalized_cycle_product (p q : ι → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, p i + q i = 1)
    (hP : ∏ i, p i = B) (hQ : ∏ i, q i = B) :
    B ≤ (1/2 : ℝ) ^ Fintype.card ι := by
  have hB : 0 ≤ B := hP ▸ Finset.prod_nonneg (fun i _ => hp i)
  have h : B^2 ≤ (1/4 : ℝ)^Fintype.card ι := by
    have hBQ : B^2 = (∏ i, p i)*(∏ i, q i) := by rw [hP, hQ, pow_two]
    rw [hBQ, ← Finset.prod_mul_distrib]
    rw [← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · exact fun i _ => mul_nonneg (hp i) (hq i)
    · intro i hi
      nlinarith [sq_nonneg (p i-q i), hs i]
  have he : ((1/2 : ℝ)^Fintype.card ι)^2 = (1/4 : ℝ)^Fintype.card ι := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hR : 0 ≤ (1/2 : ℝ)^Fintype.card ι := by positivity
  nlinarith

lemma average_ge_of_product (x : ι → ℝ) (a : ℝ) (hx : ∀ i, 0 ≤ x i) (ha : 0 ≤ a)
    (hprod : a^Fintype.card ι ≤ ∏ i, x i) :
    a ≤ (∑ i, x i)/(Fintype.card ι : ℝ) := by
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean (univ : Finset ι) (fun _ => (1:ℝ)) x
    (fun _ _ => zero_le_one) (by simpa using hcard) (fun i _ => hx i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ a ^ Fintype.card ι) hprod (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_inv_cancel₀ (ne_of_gt hcard), Real.rpow_one] at hm
  exact hm.trans h

lemma normalized_forest_average (p q : ι → ℝ) (f : ι → Option Bool) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, p i + q i = 1)
    (hB : 0 < B) (hP : ∏ i, p i = B) (hQ : ∏ i, q i = B) :
    (2:ℝ)^rootCount f ≤ (∑ r, forestWeight p q f r / B)/(Fintype.card ι : ℝ) := by
  classical
  have hcap := normalized_cycle_product p q B hp hq hs hP hQ
  apply average_ge_of_product _ _ (fun r => div_nonneg (Finset.prod_nonneg (fun i hi => by
    cases hf : f i with
    | none => simp
    | some b => cases b <;> simp [hp, hq])) hB.le) (by positivity)
  change ((2:ℝ)^rootCount f) ^ Fintype.card ι ≤ ∏ r, forestWeight p q f r / B
  rw [Finset.prod_div_distrib, product_rotation p q f B hP hQ, Finset.prod_const, Finset.card_univ]
  have hr : rootCount f ≤ Fintype.card ι := by
    unfold rootCount
    exact Finset.card_filter_le _ _
  have he : B ^ Fintype.card ι = B^(Fintype.card ι-rootCount f)*B^rootCount f := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  rw [he, div_mul_eq_div_div, div_self (by positivity)]
  apply (le_div_iff₀ (by positivity : 0 < B ^ rootCount f)).2
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
  have hbase : 2^Fintype.card ι * B ≤ 1 := by
    calc
      _ ≤ 2^Fintype.card ι * (1/2:ℝ)^Fintype.card ι := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^Fintype.card ι * B) hbase (rootCount f)

#print axioms normalized_cycle_product
#print axioms average_ge_of_product
#print axioms normalized_forest_average
end HiddenCactus
