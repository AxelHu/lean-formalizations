import EMTruncate
import EMLowTree

/-! # The finite estimate for a shell grouped by the last exponent -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- A bound conditional only on the shorter prefix estimates. The mark sets
vary with the word, as do both the active sites and their scores. -/
theorem reverse_count (s : Finset ℕ) (F : ℕ → Finset ℕ) (C : ℕ → ℕ → ℝ)
    (m : ℕ) {b n L M : ℕ} {γ w B Y E : ℝ}
    (r : ℝ) (I : ℕ → Finset ℕ) (T : ℕ → ℕ → Finset ℝ) (A : ℕ → ℕ)
    (hb : 0 < b) (hL : 0 < L) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hB : 0 ≤ B)
    (hp : (M:ℝ)/(b:ℝ)^L ≤ Real.exp (-γ * (w * L)))
    (hi : ∀ k, L ≤ k → k ≤ n → (I k).Nonempty)
    (ha : ∀ k, L ≤ k → k ≤ n → 0 < A k)
    (hcop : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, Nat.Coprime q b)
    (hm : ∀ k, L ≤ k → k ≤ n → ∀ q ∈ I k, (I k).card * (T k q).card ≤ A k * M)
    (hh : ∀ u ∈ s, ∀ k ∈ F u, L ≤ k → A k ≤ ((I k).filter fun q =>
      meets (T k q) (arc (b^k) (b^(k-L)) q (low b k u) r)).card)
    (hn : ∀ x ∈ s, (F x).Nonempty)
    (hr : ∀ x ∈ s, ∀ i ∈ F x, i ≤ n)
    (hc : ∀ x ∈ s, ∀ i ∈ F x, 0 ≤ C x i)
    (he : ∀ x ∈ s, w*(F x).card ≤ E)
    (hload : ∀ x ∈ s, retained (Y+w) E m < ((m:ℝ)+1)*w*∑ i ∈ F x, C x i^m)
    (front : ∀ a ≤ n, ∀ c : ℝ, ∀ t ⊆ s, (∀ x ∈ t, a ∈ F x ∧ c ≤ C x a) →
      loadAt t (low b) b a ≤ B * Real.exp (-γ*c)) :
    loadAt s (low b) b n ≤ header n L * (B * Real.exp (-γ * (Y - 2*w*L))) := by
  apply combine s F C (low b) m (δ := 0) hL (by omega) hw hg hB (by positivity) hp hr
    (fun x hx => threshold (hn x hx) (hc x hx) hw (he x hx) (hload x hx)) front
  intro a han S t ht hends hsep hhit
  have hl : ∀ k ∈ S, L ≤ k := fun k hk => (Nat.le_add_left L a).trans (hends k hk).1
  have hu : ∀ k ∈ S, k ≤ n := fun k hk => (hends k hk).2
  apply count_low t S r I T A hb han (fun k hk => (hends k hk).1) hu hsep
    (fun k h => hi k (hl k h) (hu k h)) (fun k h => ha k (hl k h) (hu k h))
    (fun k h => hcop k (hl k h) (hu k h)) (fun k h => hm k (hl k h) (hu k h))
  intro k hk u hu'
  obtain ⟨j,hj,_,heq⟩ := hhit _ hu' k hk
  rw [Nat.add_zero] at heq
  exact hh u (ht hu') k (heq ▸ hj) (hl k hk)

end Empirical
