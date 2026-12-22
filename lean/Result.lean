import Spectra
import Mix
import Marker
import Connected

/-! # A connected bounded-energy separation protected against permutations -/
noncomputable section
open Matrix Finset
namespace GaussianLoops.Tilt
variable {m n : ℕ}

def delta (m : ℕ) : ℝ := 2 * Real.log ((1 + (1/2 : ℝ)^m)/(1 - (1/2 : ℝ)^m))
def net (m n : ℕ) (s : ℝ) := state (weave m n) s

theorem delta_pos (hm : 4 ≤ m) : 0 < delta m := by
  have h₁ := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show m ≠ 0 by omega)
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  apply Real.log_pos
  rw [lt_div_iff₀ (sub_pos.mpr h₁), one_mul]
  linarith [show (0 : ℝ) < (1/2 : ℝ)^m by positivity]

theorem net_pos (m n : ℕ) {s : ℝ} (hs : s^2 = 1) : (net m n s).PosDef :=
  state_pos (weave_ortho m n) hs

theorem net_small (n : ℕ) (hm : 4 ≤ m) (A : Finset (Site m n)) (ha : A.card < m) :
    modes (net m n (-1)) A = modes (net m n 1) A :=
  small (fun _ hs => state_inv (weave_ortho m n) hs) hm A ha

theorem net_gap (n : ℕ) (hm : 4 ≤ m) (he : Even m) :
    entropy (net m n (-1)) (half m n) - entropy (net m n 1) (half m n) = n * delta m := by
  have hw (i : Fin m) : weave m n (Sum.inl i) = 1 := rfl
  rw [entropy, entropy, net, net, state_entropy (weave_ortho m n) (by norm_num) hw,
    state_entropy (weave_ortho m n) (by norm_num) hw, ← mul_sub, gap hm he]
  rfl

/-- Matching just one- and two-site spectra forces this half to be preserved. -/
theorem fixes_half (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n)
    (e : Equiv.Perm (Site m n))
    (h : ∀ A : Finset (Site m n), A.card ≤ 2 →
      modes (net m n (-1)) A = modes (net m n 1) (A.map e.toEmbedding)) :
    (half m n).map e.toEmbedding = half m n := by
  have w := weave_ortho m n
  have rel (i j : Site m n) :
      (mix (weave m n) (P m (-1)) i j)^2 = (mix (weave m n) (P m 1) (e i) (e j))^2 := by
    have h' := edge_of_spectra (net_pos m n (by norm_num : (-1:ℝ)^2 = 1))
      (net_pos m n (by norm_num : (1:ℝ)^2 = 1)) e h i j
    unfold net at h'
    rw [edge w hm (by norm_num) (state_inv w (by norm_num)),
      edge w hm (by norm_num) (state_inv w (by norm_num))] at h'
    exact mul_left_cancel₀ (by norm_num : (25/11:ℝ) ≠ 0) h'
  apply eq_of_subset_of_card_le _ (by simp)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  obtain ⟨k, hk⟩ := (marker hm he hn (by norm_num : (-1:ℝ)^2 = 1) i).mp hi
  exact (marker hm he hn (by norm_num : (1:ℝ)^2 = 1) (e i)).mpr ⟨e k, (rel i k).symm.trans hk⟩

theorem inequivalent (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n)
    (e : Equiv.Perm (Site m n)) :
    ∃ A : Finset (Site m n), modes (net m n (-1)) A ≠ modes (net m n 1) (A.map e.toEmbedding) := by
  by_contra! hh
  have hf := fixes_half hm he hn e (fun A _ => hh A)
  have heq := hh (half m n)
  rw [hf] at heq
  have hg := net_gap n hm he
  rw [entropy, entropy, moment₂, moment₂, heq, sub_self] at hg
  exact (mul_pos (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ)) (delta_pos hm)).ne hg

theorem half_size (m n : ℕ) : (half m n).card = m*n := by
  simp [half, repeatedCut, first, RingExample.first, card_image_of_injective _ Sum.inl_injective]

theorem site_size (m n : ℕ) : Fintype.card (Site m n) = 2*m*n := by
  simp [Site, V, two_mul]

/-- One statement quantifying all system sizes. The last clause excludes
even a permutation matching the spectra of all cuts. -/
theorem separation (hm : 4 ≤ m) (he : Even m) (hn : 9 ≤ n) :
    let N := net m n (-1)
    let H := net m n 1
    let A := half m n
    Fintype.card (Site m n) = 2*m*n ∧ A.card = m*n ∧
    N.PosDef ∧ H.PosDef ∧
    (∀ i, occupation N i = 25/44 ∧ occupation H i = 25/44) ∧
    (∀ i j, Relation.ReflTransGen (fun x y => N x y ≠ 0) i j ∧
            Relation.ReflTransGen (fun x y => H x y ≠ 0) i j) ∧
    (∀ B : Finset (Site m n), B.card < m → modes N B = modes H B) ∧
    0 < delta m ∧ entropy N A - entropy H A = n * delta m ∧
    (∀ e : Equiv.Perm (Site m n), ∃ B : Finset (Site m n),
      modes N B ≠ modes H (B.map e.toEmbedding)) := by
  have w := weave_ortho m n
  have a : (-1:ℝ)^2 = 1 := by norm_num
  have b : (1:ℝ)^2 = 1 := by norm_num
  exact ⟨site_size m n, half_size m n, net_pos m n a, net_pos m n b,
    fun i => ⟨energy w hm a (state_inv w a) i, energy w hm b (state_inv w b) i⟩,
    fun i j => ⟨connected hm he hn a i j, connected hm he hn b i j⟩, net_small n hm,
    delta_pos hm, net_gap n hm he, inequivalent hm he hn⟩

end GaussianLoops.Tilt
end
#print axioms GaussianLoops.Tilt.fixes_half
#print axioms GaussianLoops.Tilt.inequivalent
#print axioms GaussianLoops.Tilt.separation
