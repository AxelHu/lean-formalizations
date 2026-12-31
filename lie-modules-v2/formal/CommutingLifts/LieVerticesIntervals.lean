module
public import CommutingLifts.LieVerticesLayers

/-!
# Splitting a flag at a retained element and concatenating two interval flags
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [PartialOrder D] {l r : D}

namespace Cut

variable {m : D}

def lower (x : Chain l r) (h : m ∈ x.val) : Chain l m :=
  ⟨x.val.filter (· ≤ m),by
    refine ⟨mem_filter.mpr ⟨x.property.first,(x.property.within _ h).1⟩,
      mem_filter.mpr ⟨h,le_rfl⟩,?_,?_⟩
    · intro i hi
      exact ⟨(x.property.within _ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
    · intro i hi j hj
      exact x.property.total _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1⟩

def upper (x : Chain l r) (h : m ∈ x.val) : Chain m r :=
  ⟨x.val.filter (m ≤ ·),by
    refine ⟨mem_filter.mpr ⟨h,le_rfl⟩,
      mem_filter.mpr ⟨x.property.last,(x.property.within _ h).2⟩,?_,?_⟩
    · intro i hi
      exact ⟨(mem_filter.mp hi).2,(x.property.within _ (mem_filter.mp hi).1).2⟩
    · intro i hi j hj
      exact x.property.total _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1⟩

def concat (x : Chain l m) (y : Chain m r) : Chain l r := by
  have h : l ≤ m := (x.property.within _ x.property.first).2
  have k : m ≤ r := (y.property.within _ y.property.first).2
  refine ⟨x.val ∪ y.val,mem_union_left _ x.property.first,mem_union_right _ y.property.last,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hx|hy
    · exact ⟨(x.property.within _ hx).1,(x.property.within _ hx).2.trans k⟩
    · exact ⟨h.trans (y.property.within _ hy).1,(y.property.within _ hy).2⟩
  · intro i hi j hj
    rcases mem_union.mp hi with hx|hy <;> rcases mem_union.mp hj with ha|hb
    · exact x.property.total _ hx _ ha
    · exact Or.inl ((x.property.within _ hx).2.trans (y.property.within _ hb).1)
    · exact Or.inr ((x.property.within _ ha).2.trans (y.property.within _ hy).1)
    · exact y.property.total _ hy _ hb

theorem seam (x : Chain l m) (y : Chain m r) : m ∈ (concat x y).val :=
  mem_union_left _ x.property.last

theorem recover (x : Chain l r) (h : m ∈ x.val) :
    concat (lower x h) (upper x h) = x := by
  apply Subtype.ext
  ext i
  simp only [concat,lower,upper,mem_union,mem_filter]
  exact ⟨fun t => t.elim And.left And.left,
    fun hi => (x.property.total _ hi _ h).imp (fun e => ⟨hi,e⟩) (fun e => ⟨hi,e⟩)⟩

theorem low_concat (x : Chain l m) (y : Chain m r) :
    lower (concat x y) (seam x y) = x := by
  apply Subtype.ext
  ext i
  simp only [lower,concat,mem_filter,mem_union]
  refine ⟨fun h => h.1.elim id fun hi => ?_,fun hx => ⟨Or.inl hx,(x.property.within _ hx).2⟩⟩
  exact (le_antisymm h.2 (y.property.within _ hi).1).symm ▸ x.property.last

theorem high_concat (x : Chain l m) (y : Chain m r) :
    upper (concat x y) (seam x y) = y := by
  apply Subtype.ext
  ext i
  simp only [upper,concat,mem_filter,mem_union]
  refine ⟨fun h => h.1.elim (fun hi => ?_) id,fun hy => ⟨Or.inr hy,(y.property.within _ hy).1⟩⟩
  exact (le_antisymm (x.property.within _ hi).2 h.2).symm ▸ y.property.first

theorem rank_concat (x : Chain l m) (y : Chain m r) :
    rank (concat x y) = rank x + rank y := by
  have he : x.val ∩ y.val = {m} := by
    ext i
    rw [mem_inter,mem_singleton]
    exact ⟨fun h => le_antisymm (x.property.within _ h.1).2 (y.property.within _ h.2).1,
      by rintro rfl; exact ⟨x.property.last,y.property.first⟩⟩
  have e := card_union_add_card_inter x.val y.val
  rw [he,card_singleton] at e
  simp only [rank,concat]
  omega

theorem rank_cut (x : Chain l r) (h : m ∈ x.val) :
    rank x = rank (lower x h) + rank (upper x h) :=
  (congrArg rank (recover x h)).symm.trans (rank_concat _ _)

end Cut
end Flags

end LieVertices

end
end CommutingLifts
