module
public import CommutingLifts.LieVerticesRelativeObstruction
public import CommutingLifts.LieVerticesRelativeFixedDirections

/-!
# The modular quotient on the second factor and on the original affine module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

namespace Origin

variable (m : Origin K V) {U D X : Submodule K V} [FiniteDimensional K V]

variable [Fintype (Space K V)] [Fintype U] [Fintype K]


open Translations

abbrev shortDirections (R A : Type) [CommRing R] [AddCommGroup A] [Module R A]
    (U : Submodule K V) :=
  truncated R A (toDual m.axis) (toDual U ⊓ toDual m.axis)

def secondQuotient (R : Type) [CommRing R] (hp : (Fintype.card K : R) = 0) (h : U ≤ m.plane) :
    Subquotient (A := ↥(relative R U)) ((m.action h h).fixed R R)
      (LinearMap.range ((m.action h h).norm R R)) ≃ₗ[R] m.shortDirections R R U :=
  (m.fibres h).obstruction m.cut (m.side h) R R Fintype.card_pos (fun x => by
    rw [nsmul_eq_mul,hp,zero_mul])

def modularQuotient (R : Type) [CommRing R] (hp : (Fintype.card K : R) = 0) (h : U ≤ m.plane) :
    Subquotient (A := ↥(m.affine R)) (m.invariants R h) (m.image R h) ≃ₗ[R]
      m.shortDirections R (m.smaller R U) U :=
  quotientOnto (A := ↥(m.affine R)) (B := ↥(m.shortDirections R (m.smaller R U) U))
    (m.invariants R h) (m.image R h)
    ((terminal R (m.smaller R U) (toDual m.axis) (toDual U ⊓ toDual m.axis)).comp
      (m.fixedDirections R hp h).toLinearMap)
    (m.fixed_image hp h)
    ((terminal_surjective R (m.smaller R U) inf_le_right).comp
      (m.fixedDirections R hp h).surjective)

theorem modularQuotient_at {R : Type} [CommRing R] (hp : (Fintype.card K : R) = 0)
    (h : U ≤ m.plane) (f : m.invariants R h) (a : List (Space K V)) :
    (m.modularQuotient R hp h (Submodule.Quotient.mk f)).val a =
      lastFace (portion (toDual m.axis) (m.split R h f.val).val) a := by
  rw [modularQuotient,quotientOnto_apply]
  rfl

end Origin
end Primal

end
end CommutingLifts.LieVertices.Relative
