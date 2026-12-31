module
public import CommutingLifts.LieVerticesRestrictSlice

/-!
# Inducing an endomorphism by a trace supported at one position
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

def isolate : End K Z →ₗ[K] End K Y where
  toFun b := D.entry.comp (b.comp D.atBase)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem isolate_apply (b : End K Z) (y : Y) :
    D.isolate b y = D.entry (b (D.atBase y)) := rfl

theorem isolate_inc (h : H) (b : End K Z) :
    D.isolate (h • b) = D.inc h • D.isolate b := by
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ : ∃ v, y = act K G Y (D.inc h) v :=
    ⟨act K G Y (D.inc h)⁻¹ y, by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one];rfl⟩
  change D.entry (act K H Z h (b (act K H Z h⁻¹ (D.atBase (act K G Y (D.inc h) v))))) =
    act K G Y (D.inc h) (D.isolate b (act K G Y (D.inc h)⁻¹ (act K G Y (D.inc h) v)))
  rw [D.atBase_action,map_smul,← mul_apply_eq_comp (act K H Z h⁻¹),← map_mul,
    inv_mul_cancel,map_one,one_apply_eq_self,map_smul,map_smul,map_smul,
    ← mul_apply_eq_comp (act K G Y (D.inc h)⁻¹),← map_mul,
    inv_mul_cancel,map_one,one_apply_eq_self,isolate_apply,D.step]

theorem atBase_shift (u : U) (f : U → Z) :
    D.atBase (act K G Y (u.val)⁻¹ (D.unfoldMap f)) = f u := by
  change D.atBase (act K G Y (u⁻¹ : U).val (D.unfoldMap f)) = _
  rw [← D.translate_apply]
  change D.unfoldMap.symm (D.unfoldMap _) 1 = _
  rw [D.unfoldMap.symm_apply_apply]
  change f (u⁻¹⁻¹*1) = _
  rw [inv_inv,mul_one]

theorem isolate_total (f : J) (b : E) (h : ∀ z, b.val (D.entry z) = D.entry (f.val z)) :
    ∑ u : U, u.val • D.isolate f.val = b.val := by
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := D.unfoldMap.surjective y
  rw [LinearMap.sum_apply]
  conv => rhs; rw [D.expand,map_sum]
  apply sum_congr rfl
  intro u _
  change act K G Y u.val (D.entry (f.val (D.atBase (act K G Y u.val⁻¹ (D.unfoldMap v))))) =
    asLinear b (MonoidAlgebra.of K G u.val • D.entry (v u))
  rw [D.atBase_shift,← h,map_smul]
  rfl

end Slice
end Regular

end LieVertices

end
end CommutingLifts
