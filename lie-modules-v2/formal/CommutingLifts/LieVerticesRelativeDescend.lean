module
public import CommutingLifts.LieVerticesRelativeDual
public import CommutingLifts.LieVerticesRelativeIntervalCycles

/-!
# The actual interval below the kernel of a linear quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]


theorem codim_comap {π : V →ₗ[K] W} (h : Function.Surjective π) (X : Submodule K W) :
    dim (toDual (X.comap π)) = dim (toDual X) := by
  have hs : Function.Surjective (X.mkQ.comp π) := by
    intro y
    obtain ⟨x,rfl⟩ := X.mkQ_surjective y
    obtain ⟨z,rfl⟩ := h x
    exact ⟨z,rfl⟩
  have he := (X.mkQ.comp π).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,X.ker_mkQ,LinearMap.range_eq_top.mpr hs,
    finrank_top] at he
  have h₁ := dim_add (X.comap π)
  have h₂ := X.finrank_quotient_add_finrank
  have h₃ := dim_add X
  omega

def interval {π : V →ₗ[K] W} {U : Submodule K V} (h : Function.Surjective π)
    (hk : LinearMap.ker π = U) : Interval (toDual U) (Space K W) where
  up x := toDual ((ofDual x).comap π)
  down x := toDual ((ofDual x).map π)
  high := congrArg toDual ((Submodule.comap_bot π).trans hk)
  faithful := fun {u v} => Submodule.comap_le_comap_iff_of_surjective h (p := ofDual v) (q := ofDual u)
  preserve x := codim_comap h (ofDual x)
  right := by
    intro x hx
    change toDual (((ofDual x).map π).comap π) = x
    rw [Submodule.comap_map_eq,hk,sup_eq_left.mpr (show U ≤ ofDual x from hx)]
    rfl
  left x := congrArg toDual (Submodule.map_comap_eq_of_surjective h (ofDual x))

variable [Fintype (Space K V)] [Fintype (Space K W)]

def descend (R : Type) [CommRing R] {π : V →ₗ[K] W} {U D : Submodule K V} {D' : Submodule K W}
    (h : Function.Surjective π) (hk : LinearMap.ker π = U) (hd : D'.comap π = D) :
    quotient R U D ≃ₗ[R] relative R D' :=
  (interval h hk).read R R (D := toDual D') (congrArg toDual hd)

theorem descend_at {R : Type} [CommRing R] {π : V →ₗ[K] W} {U D : Submodule K V}
    {D' : Submodule K W} (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (hd : D'.comap π = D) (f : quotient R U D) (s : List (Space K W)) :
    (descend R h hk hd f).val s = f.val (s.map fun x => toDual ((ofDual x).comap π)) := rfl

end Primal

end
end CommutingLifts.LieVertices.Relative
