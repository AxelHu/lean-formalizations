module
public import CommutingLifts.LieVerticesRelativeNatural

/-!
# Transport through a principal lower interval of a ranked geometry
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Geometry

variable {P Q : Type} [Lattice P] [OrderBot P] [Geometry P]
    [Lattice Q] [OrderBot Q] [OrderTop Q] [Geometry Q]
    {E Y x : P} {D u v : Q} {a b : List P} {s t : List Q}


/-- A coordinate change from Q onto the full interval below E.
No condition is needed on down outside this interval. -/
structure Interval (E : P) (Q : Type) [Lattice Q] [OrderBot Q] [OrderTop Q] [Geometry Q] where
  up : Q → P
  down : P → Q
  high : up ⊤ = E
  faithful : ∀ ⦃u v⦄, up u ≤ up v ↔ u ≤ v
  preserve : ∀ u, dim (up u) = dim u
  right : ∀ ⦃x⦄, x ≤ E → up (down x) = x
  left : ∀ u, down (up u) = u

namespace Interval

variable (c : Interval E Q)

theorem bound (u : Q) : c.up u ≤ E := (c.faithful.mpr le_top).trans c.high.le

theorem low : c.up ⊥ = ⊥ := dim_bot.mp ((c.preserve ⊥).trans Geometry.zero)

theorem good (u v : Q) : c.up u ⊓ c.up v = ⊥ ↔ u ⊓ v = ⊥ := by
  constructor
  · intro h
    have hl : c.up (u ⊓ v) ≤ c.up u ⊓ c.up v :=
      le_inf (c.faithful.mpr inf_le_left) (c.faithful.mpr inf_le_right)
    rw [h,← c.low] at hl
    exact bot_unique (c.faithful.mp hl)
  · intro h
    let z := c.up u ⊓ c.up v
    have hr : c.up (c.down z) = z := c.right (inf_le_left.trans (c.bound u))
    have hl : c.down z ≤ u ⊓ v := le_inf (c.faithful.mp (hr.le.trans inf_le_left))
      (c.faithful.mp (hr.le.trans inf_le_right))
    rw [h] at hl
    rw [bot_unique hl,c.low] at hr
    exact hr.symm

theorem step (h : c.up D = Y) :
    Step E Y (c.up u) (c.up v) ↔ Step ⊤ D u v := by
  subst Y
  constructor
  · intro hv
    exact ⟨c.faithful.mp hv.le,by rw [← c.preserve v,← c.preserve u,hv.dim_eq],
      le_top,(c.good v D).mp hv.good⟩
  · intro hv
    exact ⟨c.faithful.mpr hv.le,by rw [c.preserve,c.preserve,hv.dim_eq],c.bound v,
      (c.good v D).mpr hv.good⟩

theorem walk (h : c.up D = Y) :
    Walk E Y (c.up u) (s.map c.up) ↔ Walk ⊤ D u s := by
  induction s generalizing u with
  | nil => rfl
  | cons v s ih => rw [List.map_cons,walk_cons,walk_cons,c.step h,ih]

theorem chamber (h : c.up D = Y) : Chamber E Y (s.map c.up) ↔ Chamber ⊤ D s := by
  have hw := c.walk (u := ⊥) (s := s) h
  rw [c.low] at hw
  have he : dim E = dim (⊤ : Q) := c.high ▸ c.preserve ⊤
  have hd : dim Y = dim D := h ▸ c.preserve D
  exact ⟨fun z => ⟨hw.mp z.walk,by simpa only [he,hd,List.length_map] using z.length⟩,
    fun z => ⟨hw.mpr z.walk,by simpa only [he,hd,List.length_map] using z.length⟩⟩

theorem up_down (ha : Inside E a) : (a.map c.down).map c.up = a := by
  rw [List.map_map]
  exact map_fixed fun _ hx => c.right (ha _ hx)

theorem down_up (s : List Q) : (s.map c.up).map c.down = s := by
  rw [List.map_map]
  exact map_fixed fun x _ => c.left x

theorem into (s : List Q) : Inside E (s.map c.up) := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  exact c.bound z

end Interval

end
end CommutingLifts.LieVertices.Relative
