import EMLayer

/-! # Prefix counts for disjoint tests -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {α : Type*}

theorem split_count (s : Finset α) (p q : α → ℕ) {M : ℕ}
    (h : ∀ a ∈ s.image p, ((s.filter fun x => p x = a).image q).card ≤ M) :
    (s.image q).card ≤ (s.image p).card * M := by
  refine le_trans (b := ((s.image p).biUnion fun a => (s.filter fun x => p x = a).image q).card)
    (card_le_card ?_) (card_biUnion_le.trans ?_)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨p x,mem_image_of_mem _ hx,
      mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩
  · simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ h

/-- Normalized number of prefixes. -/
def loadAt (s : Finset α) (P : ℕ → α → ℕ) (b k : ℕ) : ℝ :=
  ((s.image (P k)).card:ℝ) / (b:ℝ)^k

theorem load_nonneg (s : Finset α) (P : ℕ → α → ℕ) (b k : ℕ) : 0 ≤ loadAt s P b k := by
  unfold loadAt
  positivity

theorem load_step (s : Finset α) (P : ℕ → α → ℕ) {b j k M : ℕ} (hb : 0 < b) (hj : j ≤ k)
    (h : ∀ a ∈ s.image (P j), ((s.filter fun x => P j x = a).image (P k)).card ≤ M) :
    loadAt s P b k ≤ ((M:ℝ)/(b:ℝ)^(k-j)) * loadAt s P b j := by
  have hc : ((s.image (P k)).card:ℝ) ≤ (s.image (P j)).card * (M:ℝ) := by
    exact_mod_cast split_count s (P j) (P k) h
  unfold loadAt
  rw [div_mul_div_comm, ← pow_add, Nat.sub_add_cancel hj, mul_comm (M:ℝ)]
  exact div_le_div_of_nonneg_right hc (by positivity)

/-- Between tests the number of continuations costs at most one full word. -/
theorem load_antitone (s : Finset α) (P : ℕ → α → ℕ) {b : ℕ} (hb : 0 < b)
    (free : ∀ j k, j ≤ k → ∀ a ∈ s.image (P j),
      ((s.filter fun x => P j x = a).image (P k)).card ≤ b^(k-j)) :
    Antitone (loadAt s P b) := by
  intro j k hj
  have h := load_step s P hb hj (free j k hj)
  simpa only [Nat.cast_pow, div_self (show (b:ℝ)^(k-j) ≠ 0 by positivity), one_mul] using h

/-- The tests can share their budgets with the whole preceding prefix. -/
theorem stack {s : Finset ℕ} {L a n : ℕ} {P : ℕ → ℝ} {q : ℝ}
    (hant : Antitone P) (hq : 0 ≤ q) (han : a ≤ n)
    (hlow : ∀ k ∈ s, a+L ≤ k) (hhigh : ∀ k ∈ s, k ≤ n)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → i+L ≤ j)
    (hstep : ∀ k ∈ s, P k ≤ q * P (k-L)) :
    P n ≤ q^s.card * P a := by
  induction s using Finset.induction_on_max generalizing n with
  | empty => simpa using hant han
  | insert k s hk ih =>
    have hn : k ∉ s := fun h => lt_irrefl _ (hk k h)
    have hi := mem_insert_self k s
    have hl := hlow k hi
    have hsub : ∀ j ∈ s, j ≤ k-L := by
      intro j hj
      have := hsep j (mem_insert_of_mem hj) k hi (hk j hj)
      omega
    have htail := ih (show a ≤ k-L by omega) (fun _ h => hlow _ (mem_insert_of_mem h))
      hsub (fun i h j h' => hsep i (mem_insert_of_mem h) j (mem_insert_of_mem h'))
      (fun _ h => hstep _ (mem_insert_of_mem h))
    rw [card_insert_of_notMem hn, pow_succ', mul_assoc]
    exact (hant (hhigh _ hi)).trans
      ((hstep _ hi).trans (mul_le_mul_of_nonneg_left htail hq))

theorem count_marked (s : Finset α) (P : ℕ → α → ℕ) {L a n b M : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (han : a ≤ n)
    (free : ∀ j k, j ≤ k → ∀ z ∈ s.image (P j),
      ((s.filter fun x => P j x = z).image (P k)).card ≤ b^(k-j))
    (hlow : ∀ k ∈ S, a+L ≤ k) (hhigh : ∀ k ∈ S, k ≤ n)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j)
    (hmark : ∀ k ∈ S, ∀ z ∈ s.image (P (k-L)),
      ((s.filter fun x => P (k-L) x = z).image (P k)).card ≤ M) :
    loadAt s P b n ≤ ((M:ℝ) / (b:ℝ)^L)^S.card * loadAt s P b a := by
  apply stack (load_antitone s P hb free) (by positivity) han hlow hhigh hsep
  intro k hk
  have := hlow k hk
  have hx := load_step s P hb (show k-L ≤ k by omega) (hmark k hk)
  rwa [show k-(k-L)=L by omega] at hx

end Empirical
