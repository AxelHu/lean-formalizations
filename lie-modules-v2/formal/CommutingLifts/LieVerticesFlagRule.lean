module
public import CommutingLifts.LieVerticesFlagSquare
public import CommutingLifts.LieVerticesCritical

/-!
# An order-theoretic criterion for a triangular minor in a flag complex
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

def Inserted (i : D) (x y : Chain l r) := i ∉ x.val ∧ insert i x.val = y.val

def Flip (i : D) (x y : Chain l r) := Inserted i x y ∨ Inserted i y x

theorem Inserted.mem {i : D} {x y : Chain l r} (h : Inserted i x y) : i ∈ y.val :=
  h.2 ▸ mem_insert_self _ _

theorem Inserted.sub {i : D} {x y : Chain l r} (h : Inserted i x y) : x.val ⊆ y.val :=
  Adds.sub ⟨i,h⟩

theorem Inserted.cancel {i : D} {x y z : Chain l r}
    (h : Inserted i x z) (g : Inserted i y z) : x = y := by
  apply Subtype.ext
  ext j
  by_cases he : j = i
  · simp [he,h.1,g.1]
  · have ht : j ∈ insert i x.val ↔ j ∈ insert i y.val := by rw [h.2,g.2]
    simpa only [mem_insert,he,false_or] using ht

/-- A monotone key with a single toggle on each noncritical stratum. -/
structure Rule (l r : D) where
  key : Chain l r → ℕ
  point : Chain l r → Option D
  monotone : ∀ x y, x.val ⊆ y.val → key x ≤ key y
  same : ∀ x y, x.val ⊆ y.val → key x = key y →
    point x = point y ∧ (point x = none → x = y)
  toggle : ∀ x i, point x = some i →
    ∃ y, Flip i x y ∧ key x = key y ∧ point y = some i

namespace Rule

variable (a : Rule l r)

def Upper (x : Chain l r) := ∃ i, a.point x = some i ∧ i ∉ x.val

local notation "U" => {x : Chain l r // a.Upper x}

theorem next_cell (x : U) : ∃ y, a.key x.val = a.key y ∧
    ∃ i, a.point x.val = some i ∧ a.point y = some i ∧ Inserted i x.val y := by
  obtain ⟨i,hi,hx⟩ := x.property
  obtain ⟨y,h,hk,hy⟩ := a.toggle _ _ hi
  exact ⟨y,hk,i,hi,hy,h.resolve_right fun v => hx v.mem⟩

def mate (x : U) := (a.next_cell x).choose

theorem level (x : U) : a.key x.val = a.key (a.mate x) :=
  (a.next_cell x).choose_spec.1

theorem points (x : U) : ∃ i, a.point x.val = some i ∧ a.point (a.mate x) = some i ∧
    Inserted i x.val (a.mate x) := (a.next_cell x).choose_spec.2

theorem apart (x : U) : ¬a.Upper (a.mate x) := by
  obtain ⟨i,_,hi,h⟩ := a.points x
  rintro ⟨j,hj,hj'⟩
  cases Option.some.inj (hi.symm.trans hj)
  exact hj' h.mem

theorem injective : Function.Injective a.mate := by
  intro x y he
  obtain ⟨i,_,hi,h⟩ := a.points x
  obtain ⟨j,_,hj,g⟩ := a.points y
  rw [he] at hi h
  cases Option.some.inj (hi.symm.trans hj)
  exact Subtype.ext (h.cancel g)

theorem free_of_none (x : Chain l r) (h : a.point x = none) :
    ¬a.Upper x ∧ ∀ y, a.mate y ≠ x := by
  refine ⟨by simp [Upper,h],?_⟩
  rintro y rfl
  obtain ⟨i,_,hi,_⟩ := a.points y
  simp [h] at hi

theorem none_of_free (x : Chain l r) (h : ¬a.Upper x) (hh : ∀ y, a.mate y ≠ x) :
    a.point x = none := by
  cases he : a.point x with
  | none => rfl
  | some i =>
    exfalso
    obtain ⟨y,hy,_,hp⟩ := a.toggle _ _ he
    have hs := hy.resolve_left fun v => h ⟨i,he,v.1⟩
    let u : U := ⟨y,i,hp,hs.1⟩
    obtain ⟨j,hj,_,g⟩ := a.points u
    cases Option.some.inj (hp.symm.trans hj)
    exact hh u (Subtype.ext (g.2.symm.trans hs.2))

theorem tri (x y : U) (he : Adds y.val.val (a.mate x).val) :
    x = y ∨ a.key y.val < a.key x.val := by
  rw [a.level x]
  rcases (a.monotone _ _ he.sub).eq_or_lt with h|h
  · left
    obtain ⟨i,_,hi,hx⟩ := a.points x
    have hp := (a.same _ _ he.sub h).1.trans hi
    obtain ⟨j,hj,hj'⟩ := y.property
    cases Option.some.inj (hp.symm.trans hj)
    exact Subtype.ext (hx.cancel ⟨hj',he.named hj' hx.mem⟩)
  · exact Or.inr h

end Rule
end Flags

end LieVertices

end
end CommutingLifts
