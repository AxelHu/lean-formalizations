module
public import CommutingLifts.LieVerticesIntervals

/-!
# The product of two interval matchings at a retained point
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

theorem insert_low {i : D} {x y : Chain l m} (h : Inserted i x y) (z : Chain m r) :
    Inserted i (concat x z) (concat y z) := by
  have hn : i ∉ z.val := by
    intro hi
    have e := le_antisymm (y.property.within _ h.mem).2 (z.property.within _ hi).1
    exact h.1 (e.symm ▸ x.property.last)
  refine ⟨fun hi => hn ((mem_union.mp hi).resolve_left h.1),?_⟩
  change insert i (x.val ∪ z.val) = y.val ∪ z.val
  rw [← h.2, insert_union]

theorem insert_high {i : D} {x y : Chain m r} (h : Inserted i x y) (z : Chain l m) :
    Inserted i (concat z x) (concat z y) := by
  have hn : i ∉ z.val := by
    intro hi
    have e := le_antisymm (z.property.within _ hi).2 (y.property.within _ h.mem).1
    exact h.1 (e.symm ▸ x.property.first)
  refine ⟨fun hi => hn ((mem_union.mp hi).resolve_right h.1),?_⟩
  change insert i (z.val ∪ x.val) = z.val ∪ y.val
  rw [← h.2,union_comm z.val x.val,union_comm z.val (insert i x.val),insert_union]

variable (a : Rule l m) (b : Rule m r)

def combine (x : Chain l m) (y : Chain m r) : Option D :=
  (a.point x).or (b.point y)

theorem combine_none {x : Chain l m} {y : Chain m r} :
    combine a b x y = none ↔ a.point x = none ∧ b.point y = none := by
  unfold combine
  cases a.point x <;> simp

theorem product_toggle (x : Chain l m) (y : Chain m r) (i : D)
    (he : combine a b x y = some i) :
    ∃ u : Chain l m, ∃ v : Chain m r, Flip i (concat x y) (concat u v) ∧
      a.key x + b.key y = a.key u + b.key v ∧ combine a b u v = some i := by
  cases h : a.point x with
  | some j =>
    have h' : a.point x = some i := h.trans (by simpa [combine,h] using he)
    obtain ⟨u,hf,hk,hp⟩ := a.toggle _ _ h'
    exact ⟨u,y,hf.imp (fun p => insert_low p y) (fun p => insert_low p y),
      by rw [hk], by simp [combine,hp]⟩
  | none =>
    have h' : b.point y = some i := by simpa [combine,h] using he
    obtain ⟨v,hf,hk,hp⟩ := b.toggle _ _ h'
    exact ⟨x,v,hf.imp (fun p => insert_high p x) (fun p => insert_high p x),
      by rw [hk], by simp [combine,h,hp]⟩

def product : Layer (fun x : Chain l r => m ∈ x.val) where
  key x hx := a.key (lower x hx) + b.key (upper x hx)
  point x hx := combine a b (lower x hx) (upper x hx)
  mono x y hx hy h := Nat.add_le_add
    (a.monotone (lower x hx) (lower y hy) (filter_subset_filter _ h))
    (b.monotone (upper x hx) (upper y hy) (filter_subset_filter _ h))
  same x y hx hy h e := by
    have hl : (lower x hx).val ⊆ (lower y hy).val := filter_subset_filter _ h
    have hu : (upper x hx).val ⊆ (upper y hy).val := filter_subset_filter _ h
    have h₁ := a.monotone _ _ hl
    have h₂ := b.monotone _ _ hu
    obtain ⟨pa,qa⟩ := a.same _ _ hl (by omega)
    obtain ⟨pb,qb⟩ := b.same _ _ hu (by omega)
    refine ⟨by unfold combine; rw [pa,pb],fun hh => ?_⟩
    obtain ⟨ha,hb⟩ := (combine_none _ _).mp hh
    exact (recover x hx).symm.trans
      ((congrArg₂ concat (qa ha) (qb hb)).trans (recover y hy))
  toggle x hx i e := by
    obtain ⟨u,v,hf,hk,hp⟩ := product_toggle a b (lower x hx) (upper x hx) i e
    rw [recover] at hf
    refine ⟨concat u v,seam u v,hf,?_,?_⟩
    · rw [low_concat,high_concat,hk]
    · rw [low_concat,high_concat,hp]

theorem product_critical (x : Chain l r) (hx : m ∈ x.val) :
    (product a b).point x hx = none ↔
    a.point (lower x hx) = none ∧ b.point (upper x hx) = none := combine_none _ _

end Cut
end Flags

end LieVertices

end
end CommutingLifts
