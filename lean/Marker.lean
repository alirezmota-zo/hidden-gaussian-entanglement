import Network

/-!
# Distinguishing the two halves without site labels

The rows indexed by first sites have a coupling of magnitude 12/25. On
second sites the only unmixed cross couplings have magnitude 9/25 or 16/25.
Adjacent second sites always carry opposite mixing choices, and for n ≥ 9
the Householder matrix creates no new entry at the distinguished magnitude.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix Finset

variable {m n : ℕ} {s : ℝ}

private theorem house_symm (n : ℕ) : (house n)ᵀ = house n := by
  ext i j
  simp [house, eq_comm]

theorem house_ortho (n : ℕ) : house n * (house n)ᵀ = 1 := by
  ext i j
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [house, transpose_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp [ite_mul, mul_ite]
  split <;> field_simp <;> ring

theorem weave_ortho (m n : ℕ) : ortho (weave m n) := by
  intro i
  cases i with
  | inl i => simp [weave]
  | inr i =>
    by_cases h : Even i.val
    · simpa [weave, h] using house_ortho n
    simp [weave, h]

private theorem house_bounds (hn : 9 ≤ n) (i j : Fin n) :
    (house n i j)^2 < 1 ∧ (house n i j)^2 ≠ (3/4 : ℝ)^2 := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have ht : 0 < 2 / (n : ℝ) := by positivity
  have hu : 2 / (n : ℝ) < 1/4 := by rw [div_lt_iff₀ hp]; linarith
  unfold house
  split
  · constructor
    · nlinarith
    · exact ne_of_gt (by nlinarith)
  · constructor
    · nlinarith
    · exact ne_of_lt (by nlinarith)

private def edge (i j : Fin m) : Prop :=
  (i.val = 0 ∧ j.val + 1 = m) ∨ j.val + 1 = i.val

private theorem no_reverse (hm : 4 ≤ m) {i j : Fin m} (h : edge i j) : ¬edge j i := by
  unfold edge at *
  omega

private theorem diff_parity (he : Even m) {i j : Fin m} (h : edge i j) :
    Even i.val ↔ ¬Even j.val := by
  unfold edge at h
  simp only [Nat.even_iff] at he ⊢
  omega

private theorem shift_sq (hs : s^2 = 1) {i j : Fin m} (h : edge i j) :
    shiftCycle m s i j ^ 2 = 1 := by
  unfold edge at h
  unfold shiftCycle
  split
  · exact hs
  · rw [ite_eq_left (by tauto), one_pow]

private theorem shift_zero {i j : Fin m} (h : ¬edge i j) (s : ℝ) : shiftCycle m s i j = 0 := by
  unfold edge at h
  rw [shiftCycle, ite_eq_right (by tauto), ite_eq_right (by tauto)]

private theorem has_next (hm : 4 ≤ m) (i : Fin m) : ∃ j : Fin m, edge j i := by
  by_cases h : i.val + 1 < m
  · exact ⟨⟨i.val + 1, h⟩, Or.inr rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, by omega⟩⟩

private theorem first_marker (hm : 4 ≤ m) (hs : s^2 = 1) (i : Fin m) (a : Fin n) :
    ∃ j : Site m n, (mix (weave m n) (P m s) (Sum.inl i, a) j)^2 = (12/25 : ℝ)^2 := by
  obtain ⟨j, hj⟩ := has_next hm i
  refine ⟨(Sum.inl j, a), ?_⟩
  simp [mix, P, tilt, weave, shift_zero (no_reverse hm hj), mul_pow, shift_sq hs hj]

private theorem cross_bound (hn : 9 ≤ n) (i : Fin m) (a b : Fin n) :
    (weave m n (Sum.inr i) a b)^2 ≤ 1 ∧
      (weave m n (Sum.inr i) a b)^2 ≠ (3/4 : ℝ)^2 := by
  by_cases hi : Even i.val
  · have h := house_bounds hn a b
    simpa [weave, hi] using And.intro h.1.le h.2
  simp [weave, hi, Matrix.one_apply]
  split <;> norm_num

private theorem cross_ne (hm : 4 ≤ m) (hn : 9 ≤ n) (hs : s^2 = 1)
    (i j : Fin m) (a b : Fin n) :
    (mix (weave m n) (P m s) (Sum.inr i, a) (Sum.inl j, b))^2 ≠ (12/25 : ℝ)^2 := by
  have h := cross_bound hn i a b
  have hw : weave m n (Sum.inl j) = 1 := rfl
  simp only [mix, hw, transpose_one, Matrix.mul_one, P, tilt, fromBlocks_apply₂₁,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply, mul_pow]
  by_cases hji : edge j i
  · rw [shift_zero (no_reverse hm hji), mul_zero, sub_zero, mul_pow, shift_sq hs hji]
    intro he
    apply h.2
    linarith
  rw [shift_zero hji, mul_zero, zero_sub, neg_sq, mul_pow]
  by_cases hij : edge i j
  · rw [shift_sq hs hij]
    linarith [h.1]
  rw [shift_zero hij]
  norm_num

private theorem between (he : Even m) {i j : Fin m} (h : edge i j ∨ edge j i) :
    weave m n (Sum.inr i) * (weave m n (Sum.inr j))ᵀ = house n := by
  have ho : Even i.val ↔ ¬ Even j.val := by
    rcases h with h | h
    · exact diff_parity he h
    · exact (not_iff_comm.mp (diff_parity he h).symm).symm
  by_cases hj : Even j.val <;> simp [weave, ho, hj, house_symm]

private theorem second_ne (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n) (hs : s^2 = 1)
    (i j : Fin m) (a b : Fin n) :
    (mix (weave m n) (P m s) (Sum.inr i, a) (Sum.inr j, b))^2 ≠ (12/25 : ℝ)^2 := by
  simp only [mix, P, tilt, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, transpose_apply, mul_pow, neg_sq]
  by_cases hij : edge i j
  · rw [shift_zero (no_reverse hm hij), add_zero, shift_sq hs hij, between he (Or.inl hij)]
    linarith [(house_bounds hn a b).1]
  rw [shift_zero hij, zero_add]
  by_cases hji : edge j i
  · rw [shift_sq hs hji, between he (Or.inr hji)]
    linarith [(house_bounds hn a b).1]
  rw [shift_zero hji]
  norm_num

/-- The first half is an intrinsic set of rows, recognizable from squared entries. -/
theorem marker (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n) (hs : s^2 = 1) (i : Site m n) :
    i ∈ half m n ↔ ∃ j : Site m n, (mix (weave m n) (P m s) i j)^2 = (12/25 : ℝ)^2 := by
  rcases i with ⟨i | i, a⟩
  · exact ⟨fun _ => first_marker hm hs i a,
      fun _ => by simp [half, repeatedCut, first, RingExample.first]⟩
  · constructor
    · simp [half, repeatedCut, first, RingExample.first]
    · rintro ⟨⟨j | j, b⟩, h⟩
      · exact (cross_ne hm hn hs i j a b h).elim
      · exact (second_ne hm he hn hs i j a b h).elim

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.weave_ortho
#print axioms GaussianLoops.Tilt.marker
