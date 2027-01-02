import EMMarks

/-! # One prefix and disjoint suffix blocks for an arbitrary active set -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- Labels in s are in the order of the read. A label j can test a block
ending at j+δ, with the same δ for every group. The cutoff is a free choice. -/
theorem mark_after (s : Finset ℕ) {a n L δ : ℕ} (hL : 0 < L) (hd : δ ≤ L)
    (h : ∀ i ∈ s, i ≤ n) :
    ∃ S ∈ descriptions n L, later s a ≤ L*S.card + 2*L ∧
      (∀ k ∈ S, a+L ≤ k ∧ k ≤ n ∧ ∃ j ∈ s, a < j ∧ j+δ=k) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j) := by
  let tail := s.filter (a < ·)
  let good := tail.filter fun j => a+L ≤ j+δ ∧ j+δ ≤ n
  let bad₁ := (range L).image fun x => a+1+x
  let bad₂ := (range L).image fun x => n-x
  have hsmall : tail.card ≤ good.card + 2*L := by
    have hm : tail ⊆ good ∪ (bad₁ ∪ bad₂) := by
      intro j hj
      have ha := (mem_filter.mp hj).2
      have hb := h j (mem_filter.mp hj).1
      by_cases hl : a+L ≤ j+δ
      · by_cases hr : j+δ ≤ n
        · exact mem_union_left _ (mem_filter.mpr ⟨hj,hl,hr⟩)
        · exact mem_union_right _ (mem_union_right _
            (mem_image.mpr ⟨n-j,mem_range.mpr (by omega),by omega⟩))
      · exact mem_union_right _ (mem_union_left _
          (mem_image.mpr ⟨j-(a+1),mem_range.mpr (by omega),by omega⟩))
    have he : bad₁.card ≤ L := card_image_le.trans (le_of_eq (card_range L))
    have hf : bad₂.card ≤ L := card_image_le.trans (le_of_eq (card_range L))
    have hh := (card_le_card hm).trans (card_union_le _ _)
    have := card_union_le bad₁ bad₂
    omega
  let ends := good.image (· + δ)
  have hw : ∀ k ∈ ends, a+L ≤ k ∧ k ≤ n ∧ ∃ j ∈ s, a < j ∧ j+δ=k := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨hj,hl,hr⟩ := mem_filter.mp hj
    exact ⟨hl,hr,j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,rfl⟩
  obtain ⟨S,hS,hsub,hsize,hdis⟩ :=
    residue_marks ends hL (fun k hk => (hw k hk).2.1)
  refine ⟨S,hS,?_,fun k hk => hw k (hsub hk),hdis⟩
  have hc : ends.card = good.card := card_image_of_injective _
    (fun _ _ he => Nat.add_right_cancel he)
  change tail.card ≤ _
  omega

/-- Select a breakpoint and a reproducible list of disjoint tests at once. -/
theorem select (s : Finset ℕ) {n L δ : ℕ} (hL : 0 < L) (hd : δ ≤ L)
    (h : ∀ i ∈ s, i ≤ n) (hs : s.Nonempty) (C : ℕ → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (hC : ∀ i ∈ s, 0 ≤ C i) (m : ℕ) :
    ∃ a ∈ s, ∃ S ∈ descriptions n L, ∃ y : ℝ, 0 ≤ y ∧
      ((m:ℝ)+1) * w * (∑ j ∈ s, C j ^ m) + (max 0 (y+w-w*s.card))^(m+1)
        ≤ (y+w)^(m+1) ∧
      y ≤ C a + w*(L*S.card + (2:ℝ)*L) ∧
      (∀ k ∈ S, a+L ≤ k ∧ k ≤ n ∧ ∃ j ∈ s, a < j ∧ j+δ=k) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+L ≤ j) := by
  obtain ⟨a,ha,hp⟩ := split_exists s hs C hw hC m
  obtain ⟨S,hS,hl,hr,hsep⟩ := mark_after (a := a) s hL hd h
  refine ⟨a,ha,S,hS,C a + w*later s a,add_nonneg (hC a ha) (by positivity),hp,?_,hr,hsep⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hw) _

end Empirical
