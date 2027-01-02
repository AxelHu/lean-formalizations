import EMTruncate
import EMHighTree

/-! # The finite estimate for a band grouped by increasing height -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- A bound conditional only on the shorter prefix estimates. The mark sets
vary with the word, as do both the active sites and their scores. -/
theorem forward_count (s : Finset ℕ) (F : ℕ → Finset ℕ) (C : ℕ → ℕ → ℝ)
    (m : ℕ) {b n L M W : ℕ} {γ w B Y E : ℝ}
    (I : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℝ) (A : ℕ → ℕ)
    (hb : 0 < b) (hL : 0 < L) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hB : 0 ≤ B)
    (hp : (M:ℝ)/(b:ℝ)^L ≤ Real.exp (-γ * (w * L)))
    (hi : ∀ k, L ≤ k → k ≤ n → (I k).Nonempty)
    (ha : ∀ k, L ≤ k → k ≤ n → 0 < A k)
    (hscale : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, b^(k-L) ≤ q ∧ q ≤ W * b^(k-L))
    (hm : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, (I k).card * ((T k q).card*((W+1)*2)) ≤ A k * M)
    (hh : ∀ u ∈ s, ∀ j ∈ F u, let k := j+(L-1)
                   L ≤ k → k ≤ n → A k ≤ ((I k).filter fun q =>
      meets (T k q) (forwardArc (b^k) (b^(k-L)) q (high b n k u))).card)
    (hn : ∀ x ∈ s, (F x).Nonempty)
    (hr : ∀ x ∈ s, ∀ i ∈ F x, i ≤ n)
    (hc : ∀ x ∈ s, ∀ i ∈ F x, 0 ≤ C x i)
    (he : ∀ x ∈ s, w*(F x).card ≤ E)
    (hload : ∀ x ∈ s, retained (Y+w) E m < ((m:ℝ)+1)*w*∑ i ∈ F x, C x i^m)
    (front : ∀ a ≤ n, ∀ c : ℝ, ∀ t ⊆ s, (∀ x ∈ t, a ∈ F x ∧ c ≤ C x a) →
      loadAt t (high b n) b a ≤ B * Real.exp (-γ*c)) :
    loadAt s (high b n) b n ≤ header n L * (B * Real.exp (-γ * (Y - 2*w*L))) := by
  apply combine s F C (high b n) m (δ := L-1) hL (by omega) hw hg hB (by positivity) hp hr
    (fun x hx => threshold (hn x hx) (hc x hx) hw (he x hx) (hload x hx)) front
  intro a han S t ht hends hsep hhit
  have hl : ∀ k ∈ S, L ≤ k := fun k hk => (Nat.le_add_left L a).trans (hends k hk).1
  have hu : ∀ k ∈ S, k ≤ n := fun k hk => (hends k hk).2
  apply count_high t (W := W) S I T A hb han (fun k hk => (hends k hk).1) hu hsep
    (fun k h => hi k (hl k h) (hu k h)) (fun k h => ha k (hl k h) (hu k h))
    (fun k h => hscale k (hl k h) (hu k h)) (fun k h => hm k (hl k h) (hu k h))
  intro k hk u hu'
  obtain ⟨j,hj,_,heq⟩ := hhit _ hu' k hk
  subst k
  exact hh u (ht hu') j hj (hl _ hk) (hu _ hk)

end Empirical
