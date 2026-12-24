import CactusAMGM
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators
open Finset
namespace HiddenCactus
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [AddGroup ι]

def unitRow (i : ι) : ι → ℝ := fun j => if i=j then 1 else 0

def patternRow (e : ι) (i : ι) (b : Option Bool) : ι → ℝ :=
  match b with
  | none => unitRow i
  | some true => unitRow i - unitRow (i+e)
  | some false => unitRow i - unitRow (i-e)

def patternCoeff (p q : ι → ℝ) (z : ℝ) (i : ι) (b : Option Bool) : ℝ :=
  match b with
  | none => 1-z
  | some true => z*p i
  | some false => z*q i

def stochasticCycle (e : ι) (p q : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => p i * unitRow (i+e) j + q i * unitRow (i-e) j

def patternMatrix (e : ι) (f : ι → Option Bool) : Matrix ι ι ℝ :=
  fun i => patternRow e i (f i)

theorem actual_pattern_expansion (e : ι) (p q : ι → ℝ) (z : ℝ)
    (hs : ∀ i, p i + q i = 1) :
    (1-z • stochasticCycle e p q).det =
    ∑ f : ι → Option Bool, (∏ i, patternCoeff p q z i (f i)) * (patternMatrix e f).det := by
  classical
  let F : MultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ := Matrix.detRowAlternating.toMultilinearMap
  have heq : (1-z • stochasticCycle e p q : Matrix ι ι ℝ) = fun i =>
      ∑ b : Option Bool, patternCoeff p q z i b • patternRow e i b := by
    ext i j
    simp [Matrix.one_apply, stochasticCycle, unitRow, patternCoeff, patternRow, Fintype.sum_option, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h : q i = 1-p i := by linarith [hs i]
    rw [h]
    split <;> split <;> split <;> ring
  rw [heq]
  change F (fun i => ∑ b : Option Bool, patternCoeff p q z i b • patternRow e i b) = _
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [F.map_smul_univ]
  rfl

#print axioms actual_pattern_expansion
end HiddenCactus
