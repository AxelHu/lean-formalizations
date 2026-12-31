module
public import CommutingLifts.LieVerticesStageAction

/-!
# The fixed-position homomorphism on endomorphism algebras
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular
namespace Slice

variable {G H K Z Y : Type} [Group G] [Group H] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    [Fintype G]

variable (D : Slice K G H Y Z)
local notation "L" => Slice.toLayer D
local notation "U" => Layer.U (Slice.toLayer D)

local notation "E" => invariantRing G (End K Y)
local notation "J" => invariantRing H (End K Z)

def compress : End K Y →ₗ[K] End K Z where
  toFun b := D.atBase.comp (b.comp D.fixed)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem compress_apply (b : End K Y) (z : Z) :
    D.compress b z = D.atBase (b (D.fixed z)) := rfl

theorem compress_inc (h : H) (b : End K Y) :
    D.compress (D.inc h • b) = h • D.compress b := by
  apply LinearMap.ext
  intro z
  let v := act K H Z h⁻¹ z
  have hz : act K H Z h v = z := by
    unfold v
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  have eq : act K G Y (D.inc h)⁻¹ (D.sign h • D.fixed z) = D.fixed v := by
    have ha := D.fixed_action h v
    rw [hz] at ha
    rw [← ha,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]
    rfl
  change D.atBase (act K G Y (D.inc h) (b (act K G Y (D.inc h)⁻¹ (D.fixed z)))) =
    act K H Z h (D.atBase (b (D.fixed v)))
  apply smul_right_injective _ (D.nz h)
  dsimp only
  rw [← map_smul,← map_smul,← map_smul,← map_smul,eq,D.atBase_action]

theorem restore (e : E) (z : Z) :
    D.fixed (D.compress e.val z) = e.val (D.fixed z) := by
  refine D.generate_fixed (fun g => ?_)
  change act K G Y g.val (asLinear e (D.fixed z)) = asLinear e (D.fixed z)
  rw [act_apply,← map_smul]
  exact congrArg (asLinear e) (D.stable g z)

def reduce : E →+* J where
  toFun e := ⟨D.compress e.val, fun h => by rw [← D.compress_inc,e.property]⟩
  map_zero' := Subtype.ext (map_zero D.compress)
  map_one' := Subtype.ext (LinearMap.ext D.read_fixed)
  map_add' a b := Subtype.ext (map_add D.compress a.val b.val)
  map_mul' a b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change D.atBase (a.val (b.val (D.fixed z))) =
      D.atBase (a.val (D.fixed (D.compress b.val z)))
    rw [D.restore]

theorem read (e : E) (z : Z) :
    D.fixed ((D.reduce e).val z) = e.val (D.fixed z) := D.restore e z

end Slice
end Regular

end LieVertices

end
end CommutingLifts
