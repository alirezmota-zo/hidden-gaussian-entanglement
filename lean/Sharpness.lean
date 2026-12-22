import EntropyBound
import Balanced
import Ceiling
import VonGap

/-! # A witness for the exponential rate in the entropy bound -/
noncomputable section
namespace GaussianLoops.Tilt

private theorem log_ratio_lb {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    2*u ≤ Real.log ((1+u)/(1-u)) := by
  let f := fun x : ℝ => Real.log (1+x) - Real.log (1-x) - 2*x
  let g := fun x : ℝ => 1/(1+x) - (-1)/(1-x) - 2
  have der (x : ℝ) (hx : x ∈ Set.Icc 0 u) : HasDerivAt f (g x) x := by
    have hp : 1+x ≠ 0 := by linarith [hx.1]
    have hm : 1-x ≠ 0 := by linarith [hx.2]
    simpa [f, g] using! ((((hasDerivAt_id' x).const_add 1).log hp).sub
      (((hasDerivAt_id' x).const_sub 1).log hm)).sub ((hasDerivAt_id' x).const_mul 2)
  have mono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Set.Icc 0 u := interior_subset hx
    have hp : 0 < 1+x := by linarith [hx'.1]
    have hm : 0 < 1-x := by linarith [hx'.2]
    unfold g
    field_simp
    nlinarith [sq_nonneg x]
  have hl := mono (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le)
  simp [f] at hl
  rw [Real.log_div (by linarith) (by linarith)]
  exact hl hu.le

/-- A labelled balanced ring realizes the lower rate with every squared
mode bounded by the same ceiling on every subset. The connected version
of this particular rate witness is a separate argument in the paper. -/
theorem lower_rate {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    let d := k/2+1
    let m := 2*d
    let N := flat m (-1) r
    let H := flat m 1 r
    let L := ((1+r^2)/(1-r^2))^2
    N.PosDef ∧ H.PosDef ∧
    (∀ B : Finset (V m), B.card ≤ k → modes N B = modes H B) ∧
    (∀ B : Finset (V m), (∀ y ∈ modes N B, y ≤ L) ∧ (∀ y ∈ modes H B, y ≤ L)) ∧
    4 * (r^2)^d ≤ entropy N (first m) - entropy H (first m) := by
  intro d m N H L
  have hm : 4 ≤ m := by unfold m d; omega
  have he : Even m := even_two_mul d
  obtain ⟨hn,hp,h⟩ := RingExample.ring_entropy hm he hr hu
  refine ⟨hn,hp,fun B hb => balanced_small hm (flat_valid hr hu) B (by unfold m d; omega),
    fun B => ⟨flat_ceiling (by norm_num : (-1:ℝ)^2 = 1) hr hu B,
      flat_ceiling (by norm_num : (1:ℝ)^2 = 1) hr hu B⟩, ?_⟩
  change _ ≤ -Real.log (moment₂ (RingExample.prec (shiftCycle m (-1)) (cycleT r))
    (RingExample.first m)) - (-Real.log (moment₂ (RingExample.prec (shiftCycle m 1)
      (cycleT r)) (RingExample.first m)))
  rw [h, ← pow_mul]
  have hv := log_ratio_lb (pow_pos hr m) (pow_lt_one₀ hr.le hu (by omega))
  change 4*r^m ≤ _
  linarith

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.lower_rate
