import EMFamilies
import Mathlib.Data.Finset.Prod

/-! # The finite bound combining the two savings for each word -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

variable {α : Type*}

/-- A uniform power threshold in the natural bit units of the read. -/
def charge (F : Finset ℕ) (C : ℕ → ℝ) (w Y : ℝ) (m : ℕ) : Prop :=
  F.Nonempty ∧ (∀ i ∈ F, 0 ≤ C i) ∧
  ∀ y : ℝ, 0 ≤ y → ((m:ℝ)+1) * w * (∑ j ∈ F, C j ^ m) +
    (max 0 (y+w-w*F.card))^(m+1) ≤ (y+w)^(m+1) → Y ≤ y

/-- Every word in the given family admits the indicated early prefix and all
the recorded later tests. The class requires no other activity information. -/
def part (s : Finset α) (F : α → Finset ℕ) (C : α → ℕ → ℝ)
    (w Y : ℝ) (n L δ a : ℕ) (S : Finset ℕ) :=
  s.filter fun x =>
    a ∈ F x ∧ Y ≤ C x a + w * (L*S.card + (2:ℝ)*L) ∧
    (∀ k ∈ S, a+L ≤ k ∧ k ≤ n ∧ ∃ j ∈ F x, a < j ∧ j+δ=k) ∧
    (∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j)

def header (n L : ℕ) : ℕ := (n+1)*(L * 2^(n/L+1))

/-- A finite estimate. The prefix and suffix charges work for individual
classes of words with arbitrary activity patterns. -/
theorem combine (s : Finset α) (F : α → Finset ℕ) (C : α → ℕ → ℝ)
    (P : ℕ → α → ℕ) (m : ℕ) {b n L δ : ℕ} {γ w B Y q : ℝ}
    (hL : 0 < L) (hd : δ ≤ L) (hw : 0 ≤ w) (hg : 0 ≤ γ) (hb : 0 ≤ B)
    (hq : 0 ≤ q) (hp : q ≤ Real.exp (-γ * (w * L)))
    (hi : ∀ x ∈ s, ∀ i ∈ F x, i ≤ n)
    (hc : ∀ x ∈ s, charge (F x) (C x) w Y m)
    (front : ∀ a ≤ n, ∀ c : ℝ, ∀ t ⊆ s,
      (∀ x ∈ t, a ∈ F x ∧ c ≤ C x a) →
      loadAt t P b a ≤ B * Real.exp (-γ*c))
    (back : ∀ a ≤ n, ∀ S : Finset ℕ, ∀ t ⊆ s,
      (∀ k ∈ S, a+L ≤ k ∧ k ≤ n) →
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j) →
      (∀ x ∈ t, ∀ k ∈ S, ∃ j ∈ F x, a < j ∧ j+δ=k) →
      loadAt t P b n ≤ q^S.card * loadAt t P b a) :
    loadAt s P b n ≤ header n L * (B * Real.exp (-γ * (Y - 2*w*L))) := by
  let I := (range (n+1)) ×ˢ descriptions n L
  let f := fun p : ℕ × Finset ℕ => part s F C w Y n L δ p.1 p.2
  have hI : I.card ≤ header n L := by
    unfold I
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (description_count n L)
  refine le_trans (family s I f P b n ?_ ?_)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity))
  · intro x hx
    obtain ⟨hn,hnn,hch⟩ := hc x hx
    obtain ⟨a,ha,S,hS,y,hy0,hy,hcost,hdis,hsep⟩ :=
      select (F x) hL hd (hi x hx) hn (C x) hw hnn m
    exact ⟨(a,S),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hi _ hx _ ha)),hS⟩,
      mem_filter.mpr ⟨hx,ha,(hch y hy0 hy).trans hcost,hdis,hsep⟩⟩
  · rintro ⟨a,S⟩ has
    have ha : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp has).1)
    let t := part s F C w Y n L δ a S
    have hts : t ⊆ s := filter_subset _ _
    by_cases h : t.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨_,_,_,hmark,hsep⟩ := mem_filter.mp hx
      have ht := back a ha S t hts (fun k hk => ⟨(hmark k hk).1,(hmark k hk).2.1⟩)
        hsep (fun y hy k hk => ((mem_filter.mp hy).2.2.2.1 k hk).2.2)
      let c := Y - w * (L*S.card + (2:ℝ)*L)
      have hf := front a ha c t hts (fun y hy =>
        ⟨(mem_filter.mp hy).2.1,sub_le_iff_le_add.mpr (mem_filter.mp hy).2.2.1⟩)
      exact ht.trans (expense hg hb (load_nonneg _ _ _ _) (by unfold c; rw [sub_add_cancel]) hq hp hf)
    · change loadAt t P b n ≤ _
      rw [not_nonempty_iff_eq_empty.mp h]
      simp only [loadAt,image_empty,card_empty,Nat.cast_zero,zero_div]
      positivity

end Empirical
