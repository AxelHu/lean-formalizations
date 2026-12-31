module

public import CommutingLifts.LieVerticesHigherRetract

/-!
# Eliminating a coordinate from a split inclusion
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

def first : M →ₗ[R] U := (LinearMap.fst ..).comp a.i
def second : M →ₗ[R] V := (LinearMap.snd ..).comp a.i
def back : U →ₗ[R] M := a.r.comp (LinearMap.inl ..)
def other : V →ₗ[R] M := a.r.comp (LinearMap.inr ..)

theorem sum_left (x : M) : a.back (a.first x) + a.other (a.second x) = x := by
  change a.r ((a.i x).1,0) + a.r (0,(a.i x).2) = x
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add,a.left]

def corner : U →ₗ[R] U := a.first.comp a.back

/-- If the complement of the diagonal entry is a unit, the chosen
coordinate can be dropped after modifying the retraction. -/
def discard (h : Function.Bijective ((LinearMap.id : U →ₗ[R] U) - a.corner)) :
    Retract R M V where
  i := a.second
  r := a.other + a.back.comp
    ((LinearEquiv.ofBijective _ h).symm.toLinearMap.comp (a.first.comp a.other))
  left x := by
    let e := LinearEquiv.ofBijective _ h
    have he : a.first (a.other (a.second x)) = e (a.first x) := by
      rw [show a.other (a.second x) = x - a.back (a.first x) from
        eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (a.sum_left x)),map_sub]
      rfl
    change a.other (a.second x) + a.back (e.symm (a.first (a.other (a.second x)))) = x
    rw [he,e.symm_apply_apply,add_comm,a.sum_left]

end Retract

end
end CommutingLifts.LieVertices.Higher
