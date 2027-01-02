import EMHigh

/-! # The forward count when the tails of different hits may vary -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

theorem count_high (s : Finset ℕ) {L a n b M W : ℕ} (S : Finset ℕ)
    (I : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℝ) (A : ℕ → ℕ)
    (hb : 0 < b) (han : a ≤ n)
    (hlow : ∀ k ∈ S, a+L ≤ k) (hhigh : ∀ k ∈ S, k ≤ n)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j)
    (hi : ∀ k ∈ S, (I k).Nonempty)
    (ha : ∀ k ∈ S, 0 < A k)
    (hq : ∀ k ∈ S, ∀ q ∈ I k, b^(k-L) ≤ q ∧ q ≤ W * b^(k-L))
    (hm : ∀ k ∈ S, ∀ q ∈ I k, (I k).card * ((T k q).card*((W+1)*2)) ≤ A k * M)
    (hh : ∀ k ∈ S, ∀ u ∈ s, A k ≤ ((I k).filter fun q =>
       meets (T k q) (forwardArc (b^k) (b^(k-L)) q (high b n k u))).card) :
    loadAt s (high b n) b n ≤ ((M:ℝ) / (b:ℝ)^L)^S.card * loadAt s (high b n) b a := by
  apply count_marked s (high b n) hb han (high_free s hb n) hlow hhigh hsep
  intro k hk z _
  apply many_sites _ (I k) (T k) (fun u q => forwardArc (b^k) (b^(k-L)) q u)
    (K := (W+1)*2) (ha k hk) _ _ (hm k hk) (hi k hk)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact hh k hk u (mem_filter.mp hu).1
  · intro q hq' t _
    obtain ⟨hsl,hla⟩ := hq k hk q hq'
    apply forward_single _ (a := z) (T := b^L) (by positivity) (by positivity) _
      hsl hla
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      have e := high_stable (b := b) (n := n) (u := x) (Nat.sub_le k L)
      have := hlow k hk
      rw [min_eq_right (hhigh k hk), show k-(k-L)=L by omega] at e
      exact e.trans (mem_filter.mp hx).2
    · have := hlow k hk
      rw [← pow_add, Nat.sub_add_cancel (show L ≤ k by omega)]

end Empirical
