import Network

/-!
# Shifted determinants on the first-site transversal

Subtracting z times the identity increases the effective coupling.
For 0 ≤ z ≤ 1 it is still strictly below one. A new cycle parameter
between 1/2 and 1 therefore gives a uniform lower bound on the
difference of the two logarithms.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix Finset

private def shiftIndex (m : ℕ) : Fin m ≃ ↥(first m) where
  toFun i := ⟨Sum.inl i, by simp [first, RingExample.first]⟩
  invFun i := Sum.elim id id i.val
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨j, _, h⟩ := mem_image.mp i.property
    change Sum.inl (Sum.elim id id i.val) = i.val
    rw [← h]
    rfl

/-- The unshifted compression, before taking a determinant. -/
private lemma compression (m : ℕ) {s : ℝ} (hs : s^2 = 1) :
    (modeMatrix (K m s) (first m)).submatrix (shiftIndex m) (shiftIndex m) =
      (36/11 : ℝ) • (1 - (4/5 : ℝ)^2 • (cycleR (shiftCycle m s))^2) := by
  rw [modeMatrix, ← Matrix.submatrix_mul_equiv _ _ _ (shiftIndex m)]
  change ((K m s)⁻¹).toBlocks₁₁ * (K m s).toBlocks₁₁ = _
  rw [inv m hs]
  have h₂ : ((36/11 : ℝ) • (1 + (5/6 : ℝ) • P m s)).toBlocks₁₁ =
      (36/11 : ℝ) • (1 + (4/5 : ℝ) • cycleR (shiftCycle m s)) := by
    ext i j
    simp [toBlocks₁₁, P, tilt, Matrix.one_apply, cycleR]
    ring
  have h₃ : (K m s).toBlocks₁₁ = 1 - (4/5 : ℝ) • cycleR (shiftCycle m s) := by
    ext i j
    simp [K, toBlocks₁₁, P, tilt, Matrix.one_apply, cycleR]
    ring
  rw [h₂, h₃, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, ← pow_two]
  module

private lemma effective_parameter {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ r : ℝ, 1/2 ≤ r ∧ r < 1 ∧ (36/11-z) * (cycleT r)^2 = 36/11 * (4/5)^2 := by
  let f : ℝ → ℝ := fun r => (36/11-z) * (cycleT r)^2
  have ht : Continuous cycleT := by
    unfold cycleT
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun x => by simp; positivity)
  have hc : Continuous f := continuous_const.mul (ht.pow 2)
  have hl : f (1/2) ≤ 36/11 * (4/5)^2 := by
    norm_num [f, cycleT]
    linarith
  have hu : 36/11 * (4/5)^2 < f 1 := by
    norm_num [f, cycleT]
    linarith
  obtain ⟨r, ⟨hr, hr'⟩, h⟩ := intermediate_value_Icc
    (by norm_num : (1/2 : ℝ) ≤ 1) hc.continuousOn ⟨hl, hu.le⟩
  exact ⟨r, hr, lt_of_le_of_ne hr' (fun he => by rw [he] at h; exact hu.ne h.symm), h⟩

private theorem shifted_det (m : ℕ) {s z r : ℝ} (hs : s^2 = 1)
    (he : (36/11-z) * (cycleT r)^2 = 36/11 * (4/5)^2) :
    (modeMatrix (K m s) (first m) - z • (1 : Matrix ↥(first m) ↥(first m) ℝ)).det =
      (36/11-z)^m * cycleDet (shiftCycle m s) r := by
  rw [← Matrix.det_submatrix_equiv_self (shiftIndex m)]
  simp only [Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.sub_apply, Pi.smul_apply,
    Matrix.submatrix_one _ (shiftIndex m).injective, compression m hs]
  have hi (M : Mat m) :
      (36/11 : ℝ) • (1 - (4/5 : ℝ)^2 • M) - z • 1 =
        (36/11-z) • (1 - (cycleT r)^2 • M) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, he]
    module
  rw [hi, Matrix.det_smul, Fintype.card_fin, cycleDet]

private lemma gap_mono {m : ℕ} (hm : 4 ≤ m) {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) :
    2 * Real.log ((1 + (1/2 : ℝ)^m)/(1 - (1/2 : ℝ)^m)) ≤
      2 * Real.log ((1 + r^m)/(1 - r^m)) := by
  have h₁ : 0 < r := by linarith
  have h₂ : r^m < 1 := pow_lt_one₀ h₁.le hr' (by omega)
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hr m
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log (div_pos (by positivity) (sub_pos.mpr (h₃.trans_lt h₂)))
  exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)

/-- Both shifted mode determinants are positive and the log gap dominates
the original unshifted entropy gap, including both endpoints of [0,1]. -/
theorem shifted_gap {m : ℕ} (hm : 4 ≤ m) (he : Even m) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let D := fun s : ℝ =>
      (modeMatrix (K m s) (first m) - z • (1 : Matrix ↥(first m) ↥(first m) ℝ)).det
    0 < D (-1) ∧ 0 < D 1 ∧
      2 * Real.log ((1 + (1/2 : ℝ)^m)/(1 - (1/2 : ℝ)^m)) ≤
        Real.log (D (-1)) / 2 - Real.log (D 1) / 2 := by
  dsimp only
  obtain ⟨r, hr, hr', hv⟩ := effective_parameter hz hz'
  have h₀ : 0 < r := by linarith
  have h : 2 ≤ m := by omega
  have hsn : (-1 : ℝ)^2 = 1 := by norm_num
  have hsp : (1 : ℝ)^2 = 1 := by norm_num
  have hn := shiftCycle_orthogonal m hsn
  have hp := shiftCycle_orthogonal m hsp
  have h₁ := cycle_det_pos he hn (shiftCycle_charpoly h (-1)) hsn h₀ hr'
  have h₂ := cycle_det_pos he hp (shiftCycle_charpoly h 1) hsp h₀ hr'
  have ha : 0 < (36/11-z)^m := pow_pos (by linarith) _
  rw [shifted_det m hsn hv, shifted_det m hsp hv]
  refine ⟨mul_pos ha h₁, mul_pos ha h₂, ?_⟩
  rw [Real.log_mul ha.ne' h₁.ne', Real.log_mul ha.ne' h₂.ne',
    add_div (Real.log _) _ 2, add_div (Real.log _) _ 2,
    add_sub_add_left_eq_sub, cycle_log_det_gap he hp (shiftCycle_charpoly h 1) hn
      (shiftCycle_charpoly h (-1)) h₀ hr']
  exact gap_mono hm hr hr'

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.shifted_gap
