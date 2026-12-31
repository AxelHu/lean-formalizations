module
public import CommutingLifts.LieVerticesGroupFibres

/-!
# Splitting a subgroup containing the chosen section
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Regular
structure Layer (G H : Type) [Group G] [Group H] extends Fibre.Section G H where
  stage : Subgroup G
  includes : ∀ h, inc h ∈ stage

namespace Layer
variable {G H : Type} [Group G] [Group H]
    (L : Layer G H)

abbrev U := L.pr.ker ⊓ L.stage

theorem trivial (u : L.U) : L.pr u.val = 1 := u.property.1

def factors : (H × L.U) ≃ L.stage where
  toFun x := ⟨L.inc x.1 * x.2.val,L.stage.mul_mem (L.includes _) x.2.property.2⟩
  invFun y := (L.pr y.val,⟨(L.inc (L.pr y.val))⁻¹*y.val,
    by
      refine ⟨MonoidHom.mem_ker.mpr ?_,L.stage.mul_mem (L.stage.inv_mem (L.includes _)) y.property⟩
      rw [map_mul,map_inv,L.split,inv_mul_cancel]⟩)
  left_inv := by
    rintro ⟨h,u⟩
    apply Prod.ext
    · change L.pr (L.inc h * u.val) = h
      rw [map_mul,L.split,L.trivial,mul_one]
    apply Subtype.ext
    change (L.inc (L.pr (L.inc h * u.val)))⁻¹ * (L.inc h * u.val) = u.val
    rw [map_mul,L.split,L.trivial,mul_one,inv_mul_cancel_left]
  right_inv y := Subtype.ext (mul_inv_cancel_left _ _)

theorem stage_card :
    Nat.card L.stage = Nat.card H * Nat.card L.U :=
  (Nat.card_congr (L.factors.symm)).trans (Nat.card_prod _ _)

def shift (h : H) (u : L.U) : L.U :=
  ⟨L.inc h * u.val * (L.inc h)⁻¹, by
    refine ⟨MonoidHom.mem_ker.mpr ?_,L.stage.mul_mem
      (L.stage.mul_mem (L.includes _) u.property.2) (L.stage.inv_mem (L.includes _))⟩
    rw [map_mul,map_mul,map_inv,L.trivial,mul_one,mul_inv_cancel]⟩

theorem shift_mul (h : H) (u : L.U) :
    (L.shift h u).val * L.inc h = L.inc h * u.val := inv_mul_cancel_right _ _

theorem shift_inv (h : H) (u : L.U) : L.shift h⁻¹ (L.shift h u) = u := by
  apply Subtype.ext
  rw [← mul_left_inj (L.inc h⁻¹),L.shift_mul,map_inv]
  change (L.inc h)⁻¹ * (L.inc h * u.val * (L.inc h)⁻¹) = _
  rw [← mul_assoc,inv_mul_cancel_left]

def perm (h : H) : Equiv.Perm L.U where
  toFun := L.shift h
  invFun := L.shift h⁻¹
  left_inv := L.shift_inv h
  right_inv u := by simpa only [inv_inv] using L.shift_inv h⁻¹ u

theorem at_one (h : H) : L.perm h 1 = 1 := by
  apply Subtype.ext
  change L.inc h * 1 * (L.inc h)⁻¹ = 1
  rw [mul_one,mul_inv_cancel]

end Layer
end Regular

end LieVertices

end
end CommutingLifts
