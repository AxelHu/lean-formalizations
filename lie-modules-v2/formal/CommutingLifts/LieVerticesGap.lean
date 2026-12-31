module
public import CommutingLifts.LieVerticesLayers

/-!
# Finding the last gap before a join reaches the upper endpoint
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags

variable {D : Type} [Lattice D] {l r z : D}

def Complement (l z r : D) := {y : D // y ⊔ z = r ∧ y ⊓ z = l}

def hits (y : Complement l z r) (x : Chain l r) := y.val ∈ x.val

abbrev EmptyPart (l z r : D) := Layer.Miss (hits (l := l) (z := z) (r := r))

structure Gap (z : D) (x : Chain l r) (a b : D) : Prop where
  left : a ∈ x.val
  right : b ∈ x.val
  joins : b ⊔ z = r
  least : ∀ i ∈ x.val, i ⊔ z = r → b ≤ i
  misses : ¬ b ⊓ z ≤ a
  last : ∀ i ∈ x.val, ¬ b ⊓ z ≤ i → i ≤ a

namespace Gap

variable {x y : Chain l r} {a b : D} (g : Gap z x a b)

include g in
theorem lt : a < b := by
  have hn : ¬b ≤ a := fun h => g.misses (inf_le_left.trans h)
  exact lt_of_le_not_ge ((x.property.total _ g.left _ g.right).resolve_right hn) hn

include g in
theorem below : a ⊔ z ≠ r := fun h => g.lt.not_ge (g.least a g.left h)

def pivot (z a b : D) := a ⊔ (b ⊓ z)

include g in
theorem left_lt : a < pivot z a b :=
  lt_of_le_not_ge le_sup_left fun h => g.misses (le_sup_right.trans h)

include g in
theorem not_top : pivot z a b ⊔ z ≠ r := by
  simpa only [pivot,sup_assoc,sup_eq_right.mpr (show b ⊓ z ≤ z from inf_le_right)] using g.below

include g in
theorem lt_right : pivot z a b < b := by
  refine (sup_le g.lt.le inf_le_left).lt_of_ne ?_
  intro h
  exact g.not_top (by rw [pivot,h,g.joins])

include g in
theorem through (i : D) (hi : i ∈ x.val) : i ≤ a ∨ pivot z a b ≤ i := by
  by_cases h : b ⊓ z ≤ i
  · have ha : a ≤ i := (x.property.total _ g.left _ hi).resolve_right
      fun k => g.misses (h.trans k)
    exact Or.inr (sup_le ha h)
  · exact Or.inl (g.last i hi h)

include g in
theorem compare {c e : D} (j : Gap z y c e) (h : x.val ⊆ y.val) :
    e ≤ b ∧ (b = e → a ≤ c) := by
  refine ⟨j.least b (h g.right) g.joins,fun he => ?_⟩
  exact j.last a (h g.left) (he ▸ g.misses)

include g in
theorem unique {c e : D} (j : Gap z x c e) : b = e ∧ a = c := by
  obtain ⟨he,ha⟩ := g.compare j (by rfl)
  obtain ⟨hb,hc⟩ := j.compare g (by rfl)
  have h := hb.antisymm he
  exact ⟨h,(ha h).antisymm (hc h.symm)⟩

variable [Fintype D]

def size (i : D) := (univ.filter (· ≤ i)).card

theorem size_lt {i j : D} (h : i < j) : size i < size j := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.trans h.le⟩
  · intro ht
    exact h.not_ge ((mem_filter.mp (ht (mem_filter.mpr ⟨mem_univ j,le_rfl⟩))).2)

theorem find (hl : l ≤ z) (hr : z ≤ r) (hx : EmptyPart l z r x) :
    ∃ b a, Gap z x a b := by
  let B := x.val.filter (fun i => i ⊔ z = r)
  have hb : B.Nonempty := ⟨r,mem_filter.mpr ⟨x.property.last,sup_eq_left.mpr hr⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image B size hb
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  have hn : ¬ j ⊓ z ≤ l := fun h =>
    hx ⟨⟨j,hj',h.antisymm (le_inf (x.property.within _ hj).1 hl)⟩,hj⟩
  let A := x.val.filter (fun i => ¬ j ⊓ z ≤ i)
  have ha : A.Nonempty := ⟨l,mem_filter.mpr ⟨x.property.first,hn⟩⟩
  obtain ⟨k,hk,ht⟩ := exists_max_image A size ha
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  refine ⟨j,k,hk,hj,hj',?_,hk',?_⟩
  · intro i hi hi'
    by_contra h
    exact (hm i (mem_filter.mpr ⟨hi,hi'⟩)).not_gt
      (size_lt (lt_of_le_not_ge ((x.property.total _ hi _ hj).resolve_right h) h))
  · intro i hi hi'
    by_contra h
    exact (ht i (mem_filter.mpr ⟨hi,hi'⟩)).not_gt
      (size_lt (lt_of_le_not_ge ((x.property.total _ hk _ hi).resolve_right h) h))

end Gap
end Flags

end LieVertices

end
end CommutingLifts
