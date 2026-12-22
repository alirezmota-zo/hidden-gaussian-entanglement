import Sharpness

/-!
# For every fixed cutoff the hidden entropy is extensive

This file collects the statements in the form used in the manuscript.
All quantities are functions of real precision matrices and squared
normal modes. The interpretation of these functions in Hilbert space
uses the analytic Gaussian dictionary in the manuscript.
-/
noncomputable section
namespace GaussianLoops.Tilt
open Matrix Finset

/-- The same constant works for the Rényi-2 and von Neumann gaps. -/
theorem hidden_entropy (k : ℕ) (hk : 2 ≤ k) :
    let m := 2*(k/2+1)
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 9 ≤ n →
    ∃ N H : Matrix (Site m n) (Site m n) ℝ, ∃ A : Finset (Site m n),
      let D := Fintype.card (Site m n)
      D = 2*m*n ∧ 2*A.card = D ∧ N.PosDef ∧ H.PosDef ∧
      (∀ i, occupation N i = 25/44 ∧ occupation H i = 25/44) ∧
      (∀ i j, Relation.ReflTransGen (fun x y => N x y ≠ 0) i j ∧
              Relation.ReflTransGen (fun x y => H x y ≠ 0) i j) ∧
      (∀ B : Finset (Site m n), B.card ≤ k → modes N B = modes H B) ∧
      entropy N A - entropy H A = c * D ∧ c * D ≤ von N A - von H A ∧
      (∀ e : Equiv.Perm (Site m n), ∃ B : Finset (Site m n),
        modes N B ≠ modes H (B.map e.toEmbedding)) ∧
      (∀ e : Equiv.Perm (Site m n), (∀ B : Finset (Site m n), B.card ≤ 2 →
        modes N B = modes H (B.map e.toEmbedding)) → A.map e.toEmbedding = A) := by
  intro m
  have hm : 4 ≤ m := by unfold m; omega
  have he : Even m := even_two_mul _
  have ht : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨delta m / (2*m), div_pos (delta_pos hm) (by positivity), ?_⟩
  intro n hn
  obtain ⟨hs,ha,hN,hH,ho,hc,hb,_,hg,hi⟩ := separation hm he hn
  have heq : delta m / (2*m) * (Fintype.card (Site m n) : ℝ) = n * delta m := by
    rw [hs]
    push_cast
    field_simp
  refine ⟨net m n (-1),net m n 1,half m n,hs,?_,hN,hH,ho,hc,
    fun B hB => hb B (by unfold m; omega),hg.trans heq.symm,
    heq.trans_le (entanglement n hm he),hi,fixes_half hm he hn⟩
  rw [hs,ha]
  exact (mul_assoc 2 m n).symm

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.hidden_entropy
#print axioms GaussianLoops.Tilt.local_to_global
#print axioms GaussianLoops.Tilt.lower_rate
