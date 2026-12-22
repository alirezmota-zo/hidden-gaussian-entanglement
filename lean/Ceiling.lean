import Skew

/-!
# A common ceiling for every marginal of a balanced ring

For a principal block B of the symmetric involution the mode matrix
is (I − t² B²)/(1 − t²). Its difference from the scalar ceiling is
therefore a nonnegative multiple of Bᴴ B.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix

def flat (m : ℕ) (s r : ℝ) := RingExample.prec (shiftCycle m s) (cycleT r)

theorem flat_valid {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    0 < 1 - (cycleT r)^2 := by
  have h : cycleT r < 1 := by
    rw [cycleT, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  have ht : 0 < cycleT r := by unfold cycleT; positivity
  nlinarith

private lemma scalar_ceiling (r : ℝ) :
    (1 - (cycleT r)^2)⁻¹ = ((1+r^2)/(1-r^2))^2 := by
  have h : 1 - (cycleT r)^2 = ((1-r^2)/(1+r^2))^2 := by
    unfold cycleT
    have hz : 1 + r^2 ≠ 0 := by positivity
    field_simp
    ring
  rw [h, ← inv_pow, inv_div]

private lemma root_ceiling {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {a y : ℝ} (hg : (a • (1 : Matrix ι ι ℝ) - M).PosSemidef)
    (hy : y ∈ M.charpoly.roots) : y ≤ a := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum] at hy
  obtain ⟨x, hx⟩ := hy.exists_hasEigenvector
  have he : M *ᵥ x = y • x := hx.apply_eq_smul
  have h := hg.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, he, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hp := (PosDef.one : (1 : Matrix ι ι ℝ).PosDef).dotProduct_mulVec_pos hx.2
  rw [Matrix.one_mulVec] at hp
  exact le_of_mul_le_mul_right (sub_nonneg.mp h) hp

private theorem flat_gap {m : ℕ} {s r : ℝ} (hs : s^2 = 1) (ht : 0 < 1 - (cycleT r)^2)
    (A : Finset (V m)) :
    ((1 - (cycleT r)^2)⁻¹ • (1 : Matrix ↥A ↥A ℝ) - modeMatrix (flat m s r) A).PosSemidef := by
  let P := RingExample.paired (shiftCycle m s)
  let B : Matrix ↥A ↥A ℝ := P.submatrix Subtype.val Subtype.val
  have hP : P.IsHermitian := RingExample.paired_symm _
  have hB : Bᴴ = B := (hP.submatrix (Subtype.val : ↥A → V m)).eq
  have hM : modeMatrix (flat m s r) A =
      (1 - (cycleT r)^2)⁻¹ • ((1 + cycleT r • B) * (1 - cycleT r • B)) := by
    rw [modeMatrix, flat, RingExample.prec_inv (shiftCycle_orthogonal m hs) ht,
      RingExample.prec, ← Matrix.smul_mul]
    simp only [Matrix.submatrix_smul, Matrix.submatrix_add, Matrix.submatrix_sub,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.submatrix_one _ Subtype.val_injective]
    rfl
  have hprod : (1 + cycleT r • B) * (1 - cycleT r • B) =
      1 - (cycleT r)^2 • (Bᴴ * B) := by
    rw [hB, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two]
    module
  rw [hM, hprod, ← smul_sub, sub_sub_cancel]
  exact ((posSemidef_conjTranspose_mul_self B).smul (sq_nonneg _)).smul
    (inv_pos.mpr ht).le

/-- Every squared normal mode lies below the same ceiling, independently
of the ring length, the sign, and the choice of sites. -/
theorem flat_ceiling {m : ℕ} {s r : ℝ} (hs : s^2 = 1) (hr : 0 < r) (hu : r < 1)
    (A : Finset (V m)) :
    ∀ y ∈ modes (flat m s r) A, y ≤ ((1+r^2)/(1-r^2))^2 := by
  intro y hy
  rw [← scalar_ceiling]
  exact root_ceiling (flat_gap hs (flat_valid hr hu) A) hy

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.flat_valid
#print axioms GaussianLoops.Tilt.flat_ceiling
