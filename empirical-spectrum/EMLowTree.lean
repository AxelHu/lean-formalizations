import EMLow

/-! # The reverse count for any prescribed disjoint set of tests -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- The number of full words is bounded by the actual number of initial low
prefixes, with a multiplicative saving for each marked group. The number of
active sites, their multipliers and their dictionaries may depend on the group. -/
theorem count_low (s : Finset ℕ) {L a n b M : ℕ} (S : Finset ℕ)
    (r : ℝ) (I : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℝ) (A : ℕ → ℕ)
    (hb : 0 < b) (han : a ≤ n)
    (hlow : ∀ k ∈ S, a+L ≤ k) (hhigh : ∀ k ∈ S, k ≤ n)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j)
    (hi : ∀ k ∈ S, (I k).Nonempty)
    (ha : ∀ k ∈ S, 0 < A k)
    (hcop : ∀ k ∈ S, ∀ q ∈ I k, Nat.Coprime q b)
    (hm : ∀ k ∈ S, ∀ q ∈ I k, (I k).card * (T k q).card ≤ A k * M)
    (hh : ∀ k ∈ S, ∀ u ∈ s, A k ≤ ((I k).filter fun q =>
       meets (T k q) (arc (b^k) (b^(k-L)) q (low b k u) r)).card) :
    loadAt s (low b) b n ≤ ((M:ℝ) / (b:ℝ)^L)^S.card * loadAt s (low b) b a := by
  apply count_marked s (low b) hb han (low_free s hb) hlow hhigh hsep
  intro k hk z _
  apply many_sites _ (I k) (T k) (fun u q => arc (b^k) (b^(k-L)) q u r)
    (K := 1) (ha k hk) _ _ _ (hi k hk)
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact hh k hk u (mem_filter.mp hu).1
  · intro q hq t _
    exact low_single s hb (Nat.sub_le _ _) (hcop k hk q hq) z r t
  · intro q hq
    simpa only [mul_one] using hm k hk q hq

end Empirical
