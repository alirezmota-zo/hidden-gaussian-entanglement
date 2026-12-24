import CactusForestDet

open scoped BigOperators
open Finset Function
namespace HiddenCactus
variable {ι : Type*} [Fintype ι] [AddCommGroup ι]

def rotatePattern (r : ι) (f : ι → Option Bool) : ι → Option Bool := fun i => f (i-r)

def rotateEquiv (r : ι) : (ι → Option Bool) ≃ (ι → Option Bool) where
  toFun := rotatePattern r
  invFun := rotatePattern (-r)
  left_inv := by intro f; ext i; simp [rotatePattern]
  right_inv := by intro f; ext i; simp [rotatePattern]

omit [Fintype ι] in
lemma next_rotate (e r : ι) (f : ι → Option Bool) (i : ι) :
    patternNext e (rotatePattern r f) (i+r) = patternNext e f i + r := by
  simp only [patternNext, rotatePattern, add_sub_cancel_right]
  cases hf : f i with
  | none => rfl
  | some b => cases b <;> simp only [sub_eq_add_neg] <;> ac_rfl

omit [Fintype ι] in
lemma iterate_rotate (e r : ι) (f : ι → Option Bool) (i : ι) (n : ℕ) :
    (patternNext e (rotatePattern r f))^[n] (i+r) = (patternNext e f)^[n] i+r := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, next_rotate, ih, Function.iterate_succ_apply]

omit [Fintype ι] in
lemma forest_rotate (e r : ι) (f : ι → Option Bool) :
    isForest e (rotatePattern r f) ↔ isForest e f := by
  constructor
  · intro h i
    obtain ⟨n, hn⟩ := h (i+r)
    exact ⟨n, by simpa only [iterate_rotate, rotatePattern, add_sub_cancel_right] using hn⟩
  · intro h i
    obtain ⟨n, hn⟩ := h (i-r)
    refine ⟨n, ?_⟩
    conv_lhs => rw [← sub_add_cancel i r]
    simpa only [iterate_rotate, rotatePattern, add_sub_cancel_right] using hn

lemma roots_rotate (r : ι) (f : ι → Option Bool) :
    rootCount (rotatePattern r f) = rootCount f := by
  classical
  unfold rootCount
  apply Finset.card_bij (fun i _ => i-r)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i hi j hj h; exact sub_left_inj.mp h
  · intro j hj
    refine ⟨j+r, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    simpa [rotatePattern] using (mem_filter.mp hj).2

lemma weight_rotate (r : ι) (p q : ι → ℝ) (f : ι → Option Bool) :
    forestWeight p q (rotatePattern r f) 0 = forestWeight p q f r := by
  classical
  unfold forestWeight
  symm
  apply Fintype.prod_equiv (Equiv.addRight r)
  intro i
  simp [rotatePattern]

#print axioms forest_rotate
#print axioms roots_rotate
#print axioms weight_rotate
end HiddenCactus
