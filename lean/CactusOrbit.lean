import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

open scoped BigOperators
open Finset
namespace HiddenCactus

variable {ι : Type*} [Fintype ι] [AddGroup ι]

def forestWeight (p q : ι → ℝ) (f : ι → Option Bool) (r : ι) : ℝ :=
  ∏ i, match f i with
    | none => 1
    | some true => p (i+r)
    | some false => q (i+r)

def rootCount (f : ι → Option Bool) : ℕ := (univ.filter fun i => f i = none).card

theorem product_rotation (p q : ι → ℝ) (f : ι → Option Bool) (B : ℝ)
    (hp : ∏ i, p i = B) (hq : ∏ i, q i = B) :
    ∏ r, forestWeight p q f r = B ^ (Fintype.card ι - rootCount f) := by
  classical
  unfold forestWeight
  rw [Finset.prod_comm]
  have h (i : ι) : (∏ r, match f i with
    | none => (1 : ℝ)
    | some true => p (i+r)
    | some false => q (i+r)) = if f i = none then 1 else B := by
    cases hfi : f i with
    | none => simp
    | some b =>
      cases b <;> simp only [Option.some_ne_none, ite_false]
      · rw [← hq]; exact Fintype.prod_equiv (Equiv.addLeft i) _ q (fun _ => rfl)
      · rw [← hp]; exact Fintype.prod_equiv (Equiv.addLeft i) _ p (fun _ => rfl)
  simp_rw [h]
  have heq : (∏ i, if f i = none then (1 : ℝ) else B) =
      ∏ i ∈ (univ : Finset ι).filter (fun i => f i ≠ none), B := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hn : f i = none <;> simp [hn]
  rw [heq, Finset.prod_const]
  congr 1
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => f i = none)
  change (univ.filter (fun i => f i = none)).card + (univ.filter (fun i => f i ≠ none)).card = Fintype.card ι at hc
  unfold rootCount
  exact Nat.eq_sub_of_add_eq (Nat.add_comm _ _ ▸ hc)

#print axioms product_rotation
end HiddenCactus
