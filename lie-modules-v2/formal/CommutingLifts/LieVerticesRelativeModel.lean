module
public import CommutingLifts.LieVerticesRelativeEndpoint
public import CommutingLifts.LieVerticesRelativeSpecialize
public import CommutingLifts.LieVerticesFlatTranslation

/-!
# An integral representation on the actual homogeneous affine cycles
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V : Type} [Group G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V]


scoped instance spaceFinite (K B : Type) [Field K] [AddCommGroup B] [Module K B]
    [Finite B] : Fintype (Space K B) := Fintype.ofFinite _

abbrev M (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] : Type :=
  ↥((standard (ZMod p) V).affine R)

def parameter (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] :
    V ≃ₗ[ZMod p] (standard (ZMod p) V).plane where
  toFun x := ⟨(0,x),rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (show x.val.1 = 0 from x.property).symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)
  map_smul' r _ := Subtype.ext (Prod.ext (smul_zero r).symm rfl)

abbrev moves (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :=
  (standard (ZMod p) V).action le_rfl le_rfl

/-- The left action uses inverse translation on flag addresses. -/
def rep (s : Flags.Flat.Shift G V) : Representation R G (M p R V) where
  toFun g := (((moves p V).move (parameter p V (s.move g⁻¹))).pull R R).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext a
    change f.val ((moves p V).send (parameter p V (s.move (1 : G)⁻¹)) a) = f.val a
    rw [inv_one,s.one,map_zero,Translations.send_zero]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext a
    change f.val ((moves p V).send (parameter p V (s.move (g*h)⁻¹)) a) =
      f.val ((moves p V).send (parameter p V (s.move h⁻¹))
        ((moves p V).send (parameter p V (s.move g⁻¹)) a))
    rw [mul_inv_rev,s.add,add_comm,map_add,Translations.send_add]

theorem rep_apply (s : Flags.Flat.Shift G V) (g : G) (f : M p R V)
    (a : List (Space (ZMod p) (ZMod p × V))) :
    (rep p R s g f).val a = f.val ((moves p V).send (parameter p V (s.move g⁻¹)) a) := rfl

theorem rep_at (s : Flags.Flat.Shift G V) (g : G) (f : M p R V)
    (a : List (Space (ZMod p) (ZMod p × V))) :
    (rep p R s g f).val ((moves p V).send (parameter p V (s.move g)) a) = f.val a := by
  rw [rep_apply,← Translations.send_add,← map_add,s.inv,add_neg_cancel,map_zero,
    Translations.send_zero]

end Affine

end
end CommutingLifts.LieVertices.Relative
