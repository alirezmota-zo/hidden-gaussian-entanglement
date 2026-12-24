import CactusDetExpansion

open scoped BigOperators
open Finset
namespace HiddenCactus
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]

theorem actual_acyclic_det (e : ι) (f : ι → Option Bool) (r : ι → ℕ)
    (hrp : ∀ i, f i = some true → r (i+e) < r i)
    (hrq : ∀ i, f i = some false → r (i-e) < r i) : (patternMatrix e f).det = 1 := by
  classical
  have hdiag (i : ι) : patternMatrix e f i i = 1 := by
    cases hf : f i with
    | none => simp [patternMatrix, patternRow, unitRow, hf]
    | some b =>
      cases b
      · have hne : i-e ≠ i := by intro h; simpa [h] using hrq i hf
        simp [patternMatrix, patternRow, unitRow, hf, hne]
      · have hne : i+e ≠ i := by intro h; simpa [h] using hrp i hf
        simp [patternMatrix, patternRow, unitRow, hf, hne]
  have hstep (i j : ι) (hij : i ≠ j) (hne : patternMatrix e f i j ≠ 0) : r j < r i := by
    cases hf : f i with
    | none => simp [patternMatrix, patternRow, unitRow, hf, hij] at hne
    | some b =>
      cases b
      · by_cases he : i-e=j
        · rw [← he]; exact hrq i hf
        · simp [patternMatrix, patternRow, unitRow, hf, hij, he] at hne
      · by_cases he : i+e=j
        · rw [← he]; exact hrp i hf
        · simp [patternMatrix, patternRow, unitRow, hf, hij, he] at hne
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [hdiag]
  · intro σ hσ hne
    have hzero : (∏ i, patternMatrix e f (σ i) i)=0 := by
      by_contra hprod
      have hfac (i : ι) : patternMatrix e f (σ i) i ≠ 0 := by
        intro h
        exact hprod (Finset.prod_eq_zero (mem_univ i) h)
      have hle (i : ι) : r i ≤ r (σ i) := by
        by_cases hsi : σ i = i
        · simp [hsi]
        · exact (hstep (σ i) i hsi (hfac i)).le
      have hex : ∃ i : ι, σ i ≠ i := by
        by_contra! hn
        apply hne
        ext i
        exact hn i
      obtain ⟨j,hj⟩ := hex
      have hlt := Finset.sum_lt_sum (fun i (_ : i ∈ univ) => hle i)
        ⟨j, mem_univ j, hstep (σ j) j hj (hfac j)⟩
      have heq : ∑ i, r (σ i) = ∑ i, r i :=
        Fintype.sum_equiv σ _ r (fun _ => rfl)
      omega
    rw [hzero, smul_zero]
  · simp

#print axioms actual_acyclic_det
end HiddenCactus
