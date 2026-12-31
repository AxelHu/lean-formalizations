module

public import CommutingLifts.LieVerticesHigherCancellation

/-!
# When a diagonal entry is invertible the whole factor splits off
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

namespace Retract

variable (a : Retract R M (U × V))

variable (h : Function.Bijective a.corner)

def split : U →ₗ[R] M :=
  a.back.comp (LinearEquiv.ofBijective _ h).symm.toLinearMap

theorem first_split (x : U) : a.first (a.split h x) = x :=
  (LinearEquiv.ofBijective _ h).apply_symm_apply x

def remove : M →ₗ[R] LinearMap.ker a.first :=
  ((LinearMap.id : M →ₗ[R] M) - (a.split h).comp a.first).codRestrict _ fun x => by
    change a.first (x - a.split h (a.first x)) = 0
    rw [map_sub,a.first_split,sub_self]

theorem remove_fixed (x : LinearMap.ker a.first) : a.remove h x.val = x := by
  apply Subtype.ext
  change x.val - a.split h (a.first x.val) = x.val
  rw [show a.first x.val = 0 from x.property,map_zero,sub_zero]

/-- The selected cyclic factor occurs in full. -/
def keep : M ≃ₗ[R] U × LinearMap.ker a.first where
  toLinearMap := a.first.prod (a.remove h)
  invFun x := x.2.val + a.split h x.1
  left_inv x := sub_add_cancel _ _
  right_inv x := by
    have he : a.first (x.2.val + a.split h x.1) = x.1 := by
      rw [map_add,show a.first x.2.val = 0 from x.2.property,a.first_split,zero_add]
    refine Prod.ext he (Subtype.ext ?_)
    change x.2.val + a.split h x.1 - a.split h (a.first (x.2.val + a.split h x.1)) = _
    rw [he,add_sub_cancel_right]

def tail : Retract R (LinearMap.ker a.first) V where
  i := a.second.comp (LinearMap.ker a.first).subtype
  r := (a.remove h).comp a.other
  left x := by
    have he := a.sum_left x.val
    rw [show a.first x.val = 0 from x.property,map_zero,zero_add] at he
    exact (congrArg (a.remove h) he).trans (a.remove_fixed h x)

end Retract

end
end CommutingLifts.LieVertices.Higher
