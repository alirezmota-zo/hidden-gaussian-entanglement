import Network

/-!
# Connectivity after Householder mixing

Each unrotated chain of first sites is connected. The second site in
layer zero has nonzero couplings to every chain. Each remaining second
site has a nonzero coupling to its own chain.
-/

noncomputable section
namespace GaussianLoops.Tilt
open Matrix Relation

variable {m n : ℕ} {s : ℝ}

private def edge (m n : ℕ) (s : ℝ) (x y : Site m n) : Prop :=
  state (weave m n) s x y ≠ 0

private lemma back {x y : Site m n} (hs : s^2 = 1) (h : edge m n s x y) :
    edge m n s y x := by
  have hsym := (pos m hs).isHermitian.isSymm.apply x.1 y.1
  have ht : (weave m n y.1 * (weave m n x.1)ᵀ) y.2 x.2 =
      (weave m n x.1 * (weave m n y.1)ᵀ) x.2 y.2 := by
    rw [← Matrix.transpose_apply (weave m n y.1 * (weave m n x.1)ᵀ) x.2 y.2,
      transpose_mul, transpose_transpose]
  unfold edge state mix at h ⊢
  rwa [hsym, ht]

private lemma reverse_path {x y : Site m n} (hs : s^2 = 1)
    (h : ReflTransGen (edge m n s) x y) : ReflTransGen (edge m n s) y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact .head (back hs he) ih

private lemma house_ne (hn : 9 ≤ n) (i j : Fin n) : house n i j ≠ 0 := by
  have hh : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd : 2 / (n : ℝ) < 1 := by rw [div_lt_iff₀ hn']; linarith
  by_cases hij : i = j
  · simp only [house, hij, ite_true]
    exact (sub_pos.mpr hd).ne'
  · simp only [house, hij, ite_false, zero_sub, neg_ne_zero]
    positivity

private lemma shift_step (hm : 4 ≤ m) (s : ℝ) {i j : Fin m} (h : i.val + 1 = j.val) :
    shiftCycle m s i j = 0 ∧ shiftCycle m s j i = 1 := by
  simp [shiftCycle, h, show j.val ≠ 0 by omega, show j.val + 1 ≠ i.val by omega,
    show ¬(i.val = 0 ∧ j.val + 1 = m) by omega]

private lemma along (hm : 4 ≤ m) (s : ℝ) (c : Fin n) {i j : Fin m}
    (h : i.val + 1 = j.val) : edge m n s (.inl i, c) (.inl j, c) := by
  obtain ⟨h₁,h₂⟩ := shift_step hm s h
  have hij : i ≠ j := by omega
  norm_num [edge, state, mix, weave, K, P, tilt, Matrix.one_apply, hij, h₁, h₂]

private lemma across (hm : 4 ≤ m) (s : ℝ) {i j : Fin m} {c d : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hd : weave m n (.inr j) d c ≠ 0) : edge m n s (.inl i, c) (.inr j, d) := by
  have hK : K m s (.inl i) (.inr j) ≠ 0 := by
    rcases h with h | h
    · obtain ⟨h₁,h₂⟩ := shift_step hm s h
      norm_num [K, P, tilt, Matrix.one_apply, h₁, h₂]
    · obtain ⟨h₁,h₂⟩ := shift_step hm s h
      norm_num [K, P, tilt, Matrix.one_apply, h₁, h₂]
  apply mul_ne_zero hK
  change (weave m n (.inl i) * (weave m n (.inr j))ᵀ) c d ≠ 0
  rwa [show weave m n (.inl i) = 1 by rfl, Matrix.one_mul, transpose_apply]

private lemma same_chain (hm : 4 ≤ m) (s : ℝ) (c : Fin n) (j : Fin m) :
    ReflTransGen (edge m n s) (.inl ⟨0, by omega⟩, c) (.inl j, c) := by
  obtain ⟨j,hj⟩ := j
  induction j with
  | zero => exact .refl
  | succ j ih =>
    exact (ih (by omega)).tail (along hm s c rfl)

/-- The support of the actual precision matrix connects all labelled sites. -/
theorem connected {m n : ℕ} (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n) {s : ℝ}
    (hs : s^2 = 1) (i j : Site m n) :
    Relation.ReflTransGen (fun x y : Site m n => state (weave m n) s x y ≠ 0) i j := by
  have _ := he
  let z : Fin m := ⟨0, by omega⟩
  let u : Fin m := ⟨1, by omega⟩
  let d : Fin n := ⟨0, by omega⟩
  let hub : Site m n := (.inr z, d)
  have ha (k : Fin m) (c : Fin n) : ReflTransGen (edge m n s) (.inl k, c) hub := by
    have h : edge m n s (.inl u, c) hub := by
      apply across hm s (.inr rfl)
      simpa [weave, z] using house_ne hn d c
    exact ((reverse_path hs (same_chain hm s c k)).trans (same_chain hm s c u)).tail h
  have reach (x : Site m n) : ReflTransGen (edge m n s) x hub := by
    rcases x with ⟨k | k, c⟩
    · exact ha k c
    have hd : weave m n (.inr k) c c ≠ 0 := by
      by_cases hp : Even k.val
      · simpa [weave, hp] using house_ne hn c c
      · simp [weave, hp]
    obtain ⟨l, hl⟩ : ∃ l : Fin m, l.val + 1 = k.val ∨ k.val + 1 = l.val := by
      by_cases hk : k.val = 0
      · exact ⟨u, .inr (by simp [u, hk])⟩
      · exact ⟨⟨k.val-1, by omega⟩, .inl (by simp; omega)⟩
    exact .head (back hs (across hm s hl hd)) (ha l c)
  exact (reach i).trans (reverse_path hs (reach j))

end GaussianLoops.Tilt
end

#print axioms GaussianLoops.Tilt.connected
