module
public import CommutingLifts.LieVerticesEmptyLayer
public import CommutingLifts.LieVerticesProductRule

/-!
# Relative flag complementation and the one-degree criterion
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

namespace Complement

variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r)

include anti in
theorem unique {y t : Complement l z r} {x : Chain l r} (hy : hits y x) (ht : hits t x) :
    y = t :=
  (x.property.total _ hy _ ht).elim (anti y t) (fun h => (anti t y h).symm)

theorem up {y : Complement l z r} {x v : Chain l r} (hy : hits y x)
    (h : x.val ⊆ v.val) : hits y v := h hy

variable [Fintype D]

def glue (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r) : Rule l r :=
  Layer.glue (hit := hits) (unique anti) up (Gap.voidLayer hl hr)
    (fun y => Cut.product (A y) (B y))

theorem critical (x : Chain l r) {y : Complement l z r} (hy : hits y x) :
    (glue hl hr anti A B).point x = none ↔
      (A y).point (Cut.lower x hy) = none ∧ (B y).point (Cut.upper x hy) = none := by
  unfold glue
  erw [Layer.point_hit (hit := hits) (unique anti) up
    (Gap.voidLayer hl hr) (fun y => Cut.product (A y) (B y)) hy]
  exact Cut.product_critical _ _ _ _

theorem contains (x : Chain l r) (hx : (glue hl hr anti A B).point x = none) :
    ∃ y : Complement l z r, hits y x := by
  by_contra h
  unfold glue at hx
  erw [Layer.point_miss (hit := hits) (unique anti) up
    (Gap.voidLayer hl hr) (fun y => Cut.product (A y) (B y)) h] at hx
  simp [Gap.voidLayer] at hx

theorem concentration {n : ℤ} (t : Complement l z r → ℤ)
    (ha : ∀ y, (A y).Single (t y)) (hb : ∀ y, (B y).Single (n-t y)) :
    (glue hl hr anti A B).Single n := by
  intro x hx
  obtain ⟨y,hy⟩ := contains hl hr anti A B _ hx
  obtain ⟨hx₁,hx₂⟩ := (critical hl hr anti A B _ hy).mp hx
  rw [Cut.rank_cut x hy,ha y _ hx₁,hb y _ hx₂]
  omega

theorem join_critical (y : Complement l z r)
    (x : (A y).cells) (v : (B y).cells) :
    (glue hl hr anti A B).point (Cut.concat x.val v.val) = none := by
  apply (critical hl hr anti A B _ (y := y) (Cut.seam _ _)).mpr
  rw [Cut.low_concat,Cut.high_concat]
  exact ⟨x.property,v.property⟩

def combine (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r) :
    (Σ y : Complement l z r, (A y).cells × (B y).cells) → (glue hl hr anti A B).cells :=
  fun p => ⟨_,join_critical hl hr anti A B p.1 p.2.1 p.2.2⟩

theorem onto : Function.Surjective (combine hl hr anti A B) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := contains hl hr anti A B _ hx
  obtain ⟨hu,hv⟩ := (critical hl hr anti A B _ hy).mp hx
  exact ⟨⟨y,⟨_,hu⟩,⟨_,hv⟩⟩,Subtype.ext (Cut.recover x hy)⟩

theorem injective : Function.Injective (combine hl hr anti A B) := by
  rintro ⟨y,x,v⟩ ⟨t,u,w⟩ h
  have he : Cut.concat x.val v.val = Cut.concat u.val w.val := congrArg Subtype.val h
  have hy : hits y (Cut.concat u.val w.val) := he ▸ Cut.seam x.val v.val
  cases unique anti hy (show hits t _ from Cut.seam u.val w.val)
  have hc : (⟨Cut.concat x.val v.val,Cut.seam x.val v.val⟩ :
      {s : Chain l r // y.val ∈ s.val}) =
      ⟨Cut.concat u.val w.val,Cut.seam u.val w.val⟩ := Subtype.ext he
  have ha := congrArg (fun s : {s : Chain l r // y.val ∈ s.val} =>
    Cut.lower s.val s.property) hc
  have hb := congrArg (fun s : {s : Chain l r // y.val ∈ s.val} =>
    Cut.upper s.val s.property) hc
  simp only [Cut.low_concat] at ha
  simp only [Cut.high_concat] at hb
  rw [Subtype.ext ha,Subtype.ext hb]

def factors (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)
    (A : ∀ y : Complement l z r, Rule l y.val)
    (B : ∀ y : Complement l z r, Rule y.val r) :
    (Σ y : Complement l z r, (A y).cells × (B y).cells) ≃ (glue hl hr anti A B).cells :=
  Equiv.ofBijective _ ⟨injective hl hr anti A B,onto hl hr anti A B⟩

end Complement
end Flags

end LieVertices

end
end CommutingLifts
