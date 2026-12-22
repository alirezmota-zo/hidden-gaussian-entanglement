import Result
import Shifted
import SpectralIntegral

/-! # von Neumann separation from a continuum of log determinants -/
noncomputable section
open Matrix Finset MeasureTheory
namespace GaussianLoops.Tilt
variable {m n : ℕ}

private def repeatIndex {ι : Type*} (n : ℕ) (A : Finset ι) :
    (↥A × Fin n) ≃ ↥(repeatedCut n A) where
  toFun p := ⟨(p.1.val, p.2), Finset.mem_product.mpr ⟨p.1.property, mem_univ p.2⟩⟩
  invFun q := (⟨q.val.1, (Finset.mem_product.mp q.property).1⟩, q.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem repeat_modes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A : Finset ι) (n : ℕ) :
    modes (copies n M) (repeatedCut n A) = n • modes M A := by
  let e := repeatIndex n A
  have he : (modeMatrix (copies n M) (repeatedCut n A)).submatrix e e =
      copies n (modeMatrix M A) := by
    rw [modeMatrix, copies_inv, ← Matrix.submatrix_mul_equiv _ _ _ e]
    exact (Matrix.blockDiagonal_mul
      (fun _ : Fin n => (M⁻¹).submatrix (Subtype.val : ↥A → ι) Subtype.val)
      (fun _ : Fin n => M.submatrix (Subtype.val : ↥A → ι) Subtype.val)).symm
  have hc (X : Matrix ↥A ↥A ℝ) :
      (copies n X).charmatrix = Matrix.blockDiagonal (fun _ : Fin n => X.charmatrix) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases h : a = b
    · subst b
      by_cases hij : i = j
      · subst j
        simp [copies]
      simp [copies, hij]
    rw [charmatrix_apply_ne _ _ _ (by simp [h]), blockDiagonal_apply_ne _ _ _ h,
      copies, blockDiagonal_apply_ne _ _ _ h]
    simp
  rw [modes, ← Matrix.charpoly_reindex e.symm, reindex_apply, Equiv.symm_symm, he,
    Matrix.charpoly, hc, det_blockDiagonal, prod_const, card_univ, Fintype.card_fin,
    Polynomial.roots_pow]
  rfl

theorem net_von (m n : ℕ) {s : ℝ} (hs : s^2 = 1) :
    von (net m n s) (half m n) = n * von (K m s) (first m) := by
  rw [von, net, state_modes (weave_ortho m n) hs (fun _ => rfl), half, repeat_modes,
    Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  rfl

theorem von_gap (hm : 4 ≤ m) (he : Even m) :
    delta m ≤ von (K m (-1)) (first m) - von (K m 1) (first m) := by
  have h₁ := fun z hz hu => (shifted_gap hm he (z := z) hz hu).1
  have h₂ := fun z hz hu => (shifted_gap hm he (z := z) hz hu).2.1
  have a := (von_continuous _ (first m) h₁).intervalIntegrable (μ := volume)
  have b := (von_continuous _ (first m) h₂).intervalIntegrable (μ := volume)
  rw [von_integral (pos m (by norm_num : (-1:ℝ)^2 = 1)) _ h₁,
    von_integral (pos m (by norm_num : (1:ℝ)^2 = 1)) _ h₂, add_sub_add_right_eq_sub,
    ← intervalIntegral.integral_sub a b]
  have c : delta m = ∫ _x in (0:ℝ)..1, delta m := by simp
  rw [c]
  apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (a.sub b)
  intro x hx
  exact (shifted_gap hm he (sq_nonneg x) (by nlinarith [hx.1, hx.2])).2.2

/-- The entropy of entanglement differs by at least the exact Rényi-2 gap. -/
theorem entanglement (n : ℕ) (hm : 4 ≤ m) (he : Even m) :
    (n : ℝ) * delta m ≤ von (net m n (-1)) (half m n) - von (net m n 1) (half m n) := by
  rw [net_von m n (by norm_num), net_von m n (by norm_num), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (von_gap hm he) (Nat.cast_nonneg n)

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.net_von
#print axioms GaussianLoops.Tilt.von_gap
#print axioms GaussianLoops.Tilt.entanglement
