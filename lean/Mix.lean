import Network

/-!
# Orthogonal mixing of repeated layers

The mixing acts separately on the copies of each original site. It preserves
positive definiteness and intertwines inversion. When the first layer is
fixed, both covariance blocks on that half are the same as for independent
copies, so all squared modes agree with multiplicities.
-/

noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt

variable {m n : ℕ} {U : V m → FM n} {s : ℝ}

/-- The orthogonal change of basis, grouped by original site. -/
def mixing (U : V m → FM n) : Matrix (Site m n) (Site m n) ℝ :=
  fun i j => if i.1 = j.1 then U i.1 i.2 j.2 else 0

theorem mix_conjugation (U : V m → FM n) (M : Full m) :
    mix U M = mixing U * copies n M * (mixing U)ᵀ := by
  have h (i j : Site m n) : (mixing U * copies n M) i j =
      U i.1 i.2 j.2 * M i.1 j.1 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [mixing, copies, Matrix.blockDiagonal_apply, ite_mul, mul_ite]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [h, transpose_apply, mixing, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j.1]
  · simp only [ite_true, mix, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem mixing_orthogonal (ho : ortho U) : mixing U * (mixing U)ᵀ = 1 := by
  have h : copies n (1 : Full m) = 1 := Matrix.blockDiagonal_one
  have hm := mix_conjugation U 1
  rw [h, Matrix.mul_one] at hm
  rw [← hm]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    simp [mix, ho i, Matrix.one_apply]
  · simp [mix, hij]

theorem state_pos (ho : ortho U) (hs : s^2 = 1) : (state U s).PosDef := by
  have he := mixing_orthogonal ho
  have hu : IsUnit (mixing U) := ⟨⟨_, _, he, mul_eq_one_comm.mp he⟩, rfl⟩
  rw [state, mix_conjugation, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, hu.posDef_star_right_conjugate_iff]
  exact copies_pos n (pos m hs)

theorem state_inv (ho : ortho U) (hs : s^2 = 1) :
    (state U s)⁻¹ = mix U (K m s)⁻¹ := by
  have he := mixing_orthogonal ho
  have hi := mul_eq_one_comm.mp he
  have hp := copies_pos n (pos m hs)
  apply Matrix.inv_eq_right_inv
  rw [state, mix_conjugation, mix_conjugation, ← copies_inv,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mixing U)ᵀ, hi,
    Matrix.mul_one, Matrix.mul_assoc _ (copies n (K m s)),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), Matrix.mul_one, he]

private theorem restrict_mix (ha : ∀ i : Fin m, U (Sum.inl i) = 1) (M : Full m) :
    (mix U M).submatrix (Subtype.val : ↥(half m n) → Site m n)
      (Subtype.val : ↥(half m n) → Site m n) =
    (copies n M).submatrix (Subtype.val : ↥(half m n) → Site m n)
      (Subtype.val : ↥(half m n) → Site m n) := by
  have h (i : ↥(half m n)) : U i.val.1 = 1 := by
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp (Finset.mem_product.mp i.property).1
    rw [← he, ha]
  ext i j
  simp only [Matrix.submatrix_apply, mix, h i, h j, Matrix.transpose_one,
    Matrix.one_apply, copies, Matrix.blockDiagonal_apply, mul_ite, mul_one, mul_zero]

/-- The cut sees the same modes as the independent copies. -/
theorem state_modes (ho : ortho U) (hs : s^2 = 1)
    (ha : ∀ i : Fin m, U (Sum.inl i) = 1) :
    modes (state U s) (half m n) = modes (copies n (K m s)) (half m n) := by
  unfold modes modeMatrix
  rw [state_inv ho hs, copies_inv, state, restrict_mix ha, restrict_mix ha]

theorem state_entropy (ho : ortho U) (hs : s^2 = 1)
    (ha : ∀ i : Fin m, U (Sum.inl i) = 1) :
    -Real.log (moment₂ (state U s) (half m n)) =
      (n : ℝ) * (-Real.log (moment₂ (K m s) (first m))) := by
  rw [moment₂, state_modes ho hs ha]
  exact copies_entropy n (pos m hs) (first m)

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.state_pos
#print axioms GaussianLoops.Tilt.state_inv
#print axioms GaussianLoops.Tilt.state_entropy
