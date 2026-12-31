module
public import CommutingLifts.LieVerticesFixedSlice

/-!
# Conjugation on the regular basis and the distinguished position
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

def move (h : H) (f : U → Z) (u : U) : Z :=
  D.sign h • act K H Z h (f ((Layer.perm L h).symm u))

theorem inc_action (h : H) (f : U → Z) :
    act K G Y (D.inc h) (D.unfoldMap f) = D.unfoldMap (D.move h f) := by
  rw [D.expand,D.expand,map_sum,
    ← Equiv.sum_comp (Layer.perm L h)
      (fun u : U => act K G Y u.val (D.entry (D.move h f u)))]
  apply sum_congr rfl
  intro u _
  rw [move,Equiv.symm_apply_apply,map_smul,map_smul]
  have e := Layer.shift_mul L h u
  change (Layer.perm L h u).val * D.inc h = D.inc h * u.val at e
  rw [← mul_apply_eq_comp,← map_mul,← e,map_mul,mul_apply_eq_comp,D.step,map_smul]

theorem atBase_action (h : H) (y : Y) :
    D.atBase (act K G Y (D.inc h) y) = D.sign h • act K H Z h (D.atBase y) := by
  obtain ⟨f,rfl⟩ := D.unfoldMap.surjective y
  rw [D.inc_action]
  change D.unfoldMap.symm (D.unfoldMap _) 1 =
    D.sign h • act K H Z h (D.unfoldMap.symm (D.unfoldMap _) 1)
  rw [D.unfoldMap.symm_apply_apply,D.unfoldMap.symm_apply_apply,move,
    (Layer.perm L h).symm_apply_eq.mpr (Layer.at_one L h).symm]

theorem fixed_action (h : H) (z : Z) :
    act K G Y (D.inc h) (D.fixed z) = D.sign h • D.fixed (act K H Z h z) := by
  rw [fixed_apply,fixed_apply,D.inc_action,← map_smul]
  rfl

theorem slide (h : H) (y : Y) :
    act K G Y (D.inc h) (D.fixed (D.atBase y)) =
      D.fixed (D.atBase (act K G Y (D.inc h) y)) := by
  rw [fixed_action,atBase_action,map_smul]

end Slice
end Regular

end LieVertices

end
end CommutingLifts
