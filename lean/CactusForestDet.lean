import CactusAcyclic
import Mathlib.LinearAlgebra.Matrix.Adjugate

open scoped BigOperators
open Finset Function Matrix
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
namespace HiddenCactus
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]

def patternNext (e : ι) (f : ι → Option Bool) (i : ι) : ι :=
  match f i with
  | none => i
  | some true => i+e
  | some false => i-e

def reachesRoot (e : ι) (f : ι → Option Bool) (i : ι) : Prop :=
  ∃ n : ℕ, f ((patternNext e f)^[n] i) = none

def isForest (e : ι) (f : ι → Option Bool) : Prop := ∀ i, reachesRoot e f i

omit [Fintype ι] [DecidableEq ι] in
lemma reach_next (e : ι) (f : ι → Option Bool) (i : ι) (hn : f i ≠ none) :
    reachesRoot e f i ↔ reachesRoot e f (patternNext e f i) := by
  constructor
  · rintro ⟨n, hn'⟩
    cases n with
    | zero => exact (hn (by simpa using hn')).elim
    | succ n => exact ⟨n, by simpa only [Function.iterate_succ_apply] using hn'⟩
  · rintro ⟨n, hn'⟩
    exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn'⟩

omit [Fintype ι] [DecidableEq ι] in
lemma rank_decreases (e : ι) (f : ι → Option Bool) (h : isForest e f) (i : ι)
    (hn : f i ≠ none) :
    Nat.find (h (patternNext e f i)) < Nat.find (h i) := by
  have hh := Nat.find_spec (h i)
  cases he : Nat.find (h i) with
  | zero => simp only [he, Function.iterate_zero, id_eq] at hh; exact (hn hh).elim
  | succ n =>
    rw [he, Function.iterate_succ_apply] at hh
    have hl := Nat.find_min' (h (patternNext e f i)) hh
    omega

omit [AddGroup ι] in
lemma unitRow_mul_sum (i : ι) (v : ι → ℝ) : (∑ j, unitRow i j * v j) = v i := by
  classical
  simp [unitRow, ite_mul, Finset.sum_ite_eq]

theorem actual_forest_det (e : ι) (f : ι → Option Bool) :
    (patternMatrix e f).det = if isForest e f then 1 else 0 := by
  classical
  by_cases h : isForest e f
  · rw [ite_eq_left h]
    let r : ι → ℕ := fun i => Nat.find (h i)
    apply actual_acyclic_det e f r
    · intro i hi
      have hh := rank_decreases e f h i (by simp [hi])
      simpa only [r, patternNext, hi] using hh
    · intro i hi
      have hh := rank_decreases e f h i (by simp [hi])
      simpa only [r, patternNext, hi] using hh
  · rw [ite_eq_right h]
    let v : ι → ℝ := fun i => if reachesRoot e f i then 0 else 1
    have hv : (patternMatrix e f) *ᵥ v = 0 := by
      ext i
      change (∑ j, patternRow e i (f i) j * v j) = 0
      cases hf : f i with
      | none =>
        simp only [patternRow, unitRow_mul_sum]
        have ht : reachesRoot e f i := ⟨0, by simp [hf]⟩
        simp [v, ht]
      | some b =>
        have hrt := reach_next e f i (by simp [hf])
        cases b
        · have hh : reachesRoot e f i ↔ reachesRoot e f (i-e) := by simpa [patternNext, hf] using hrt
          simp only [patternRow, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, unitRow_mul_sum]
          simp [v, hh]
        · have hh : reachesRoot e f i ↔ reachesRoot e f (i+e) := by simpa [patternNext, hf] using hrt
          simp only [patternRow, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, unitRow_mul_sum]
          simp [v, hh]
    obtain ⟨i, hi⟩ : ∃ i, ¬ reachesRoot e f i := by simpa [isForest] using h
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := i) (by simp [v, hi])

#print axioms actual_forest_det
end HiddenCactus
