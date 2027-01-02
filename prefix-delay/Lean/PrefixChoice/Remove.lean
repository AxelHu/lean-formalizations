module
public import PrefixChoice.Certificate

/-!
# Discarding the extra rank columns and the surviving bad inputs
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {X Y R : Type*} [Fintype Y] [Fintype R]

theorem remove_columns (f : Y ↪ X ⊕ R) (e : Finset X) :
    ∃ u : Finset Y, ∃ a : ↥u ↪ X,
      Fintype.card Y ≤ u.card + Fintype.card R + e.card ∧
      ∀ i, f i.val = Sum.inl (a i) ∧ a i ∉ e := by
  let u := univ.filter fun y => ∃ x, f y = Sum.inl x ∧ x ∉ e
  have existsPre (i : ↥u) : ∃ x, f i.val = Sum.inl x ∧ x ∉ e :=
    (mem_filter.mp i.property).2
  choose a ha using existsPre
  have hinj : Function.Injective a := by
    intro i j hij
    exact Subtype.ext (f.injective ((ha i).1.trans
      ((congrArg Sum.inl hij).trans (ha j).1.symm)))
  refine ⟨u,⟨a,hinj⟩,?_,ha⟩
  let invalid := (univ.image (Sum.inr : R → X ⊕ R)) ∪ e.image Sum.inl
  have hs : (univ \ u).image f ⊆ invalid := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    cases he : f y with
    | inr r => exact mem_union_left _ (mem_image_of_mem _ (mem_univ r))
    | inl x =>
      have hx : x ∈ e := by
        by_contra h
        exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _,x,he,h⟩)
      exact mem_union_right _ (mem_image_of_mem _ hx)
  have hl := (card_le_card hs).trans (card_union_le _ _)
  have hc := hl.trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_image_of_injective _ f.injective,card_sdiff_of_subset (subset_univ _),
    card_univ,card_univ] at hc
  omega

end PrefixChoice.Delay
