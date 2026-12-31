module
public import CommutingLifts.LieVerticesWeylAction

/-!
# Bounded finite flags, one insertion and its sign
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

structure Valid (l r : D) (s : Finset D) : Prop where
  first : l ∈ s
  last : r ∈ s
  within : ∀ x ∈ s, l ≤ x ∧ x ≤ r
  total : ∀ x ∈ s, ∀ y ∈ s, x ≤ y ∨ y ≤ x

abbrev Chain (l r : D) := {s : Finset D // Valid l r s}

theorem between (x z : Chain l r) {s : Finset D} (h : x.val ⊆ s)
    (k : s ⊆ z.val) : Valid l r s :=
  ⟨h x.property.first,h x.property.last,
    fun a ha => z.property.within a (k ha),
    fun a ha b hb => z.property.total a (k ha) b (k hb)⟩

theorem comparable (z : Chain l r) {i j : D} (hi : i ∈ z.val)
    (hj : j ∈ z.val) (hne : i ≠ j) : i < j ∨ j < i :=
  (z.property.total _ hi _ hj).imp (fun h => h.lt_of_ne hne)
    (fun h => h.lt_of_ne hne.symm)

def rank (x : Chain l r) : ℤ := x.val.card - (1 : ℤ)

def Adds (s t : Finset D) := ∃ i, i ∉ s ∧ insert i s = t

def position (s : Finset D) (i : D) := (s.filter (· < i)).card

variable {s t : Finset D} {i j : D}

omit [PartialOrder D] in
theorem Adds.card (h : Adds s t) : t.card = s.card + 1 := by
  obtain ⟨i,hi,rfl⟩ := h
  exact card_insert_of_notMem hi

omit [PartialOrder D] in
theorem Adds.sub (h : Adds s t) : s ⊆ t := by
  obtain ⟨i,_,rfl⟩ := h
  exact subset_insert _ _

omit [PartialOrder D] in
theorem Adds.only (h : Adds s t) (hi : i ∉ s) (ht : i ∈ t) :
    h.choose = i := by
  rw [← h.choose_spec.2] at ht
  exact (mem_insert.mp ht |>.resolve_right hi).symm

omit [PartialOrder D] in
theorem Adds.named (h : Adds s t) (hi : i ∉ s) (ht : i ∈ t) :
    insert i s = t := by
  simpa only [h.only hi ht] using h.choose_spec.2

theorem position_before (hi : i ∉ s) (h : i < j) :
    position (insert i s) j = position s j + 1 := by
  unfold position
  rw [filter_insert,ite_eq_left h,card_insert_of_notMem (by simp [hi])]

theorem position_after (h : ¬ i < j) :
    position (insert i s) j = position s j := by
  unfold position
  rw [filter_insert,ite_eq_right h]

variable (K : Type) [Field K]

def incidence (t s : Finset D) : K :=
  if h : Adds s t then (-1 : K) ^ position s h.choose else 0

theorem incidence_at (hi : i ∉ s) (ht : insert i s = t) :
    incidence K t s = (-1 : K) ^ position s i := by
  have h : Adds s t := ⟨i,hi,ht⟩
  rw [incidence,dite_eq_left h,h.only hi (ht ▸ mem_insert_self _ _)]

theorem incidence_ne : incidence K t s ≠ 0 ↔ Adds s t := by
  by_cases h : Adds s t
  · simp [incidence,h]
  · simp [incidence,h]

def coboundary (l r : D) : Matrix (Chain l r) (Chain l r) K :=
  Matrix.of fun x y => incidence K x.val y.val

theorem homogeneous : Cancellation.Step (fun x : Chain l r => -rank x) (coboundary K l r) := by
  intro x y h
  by_contra hn
  have he := ((incidence_ne K).mp hn).card
  change -rank x + 1 ≠ -rank y at h
  unfold rank at h
  omega

end Flags

end LieVertices

end
end CommutingLifts
