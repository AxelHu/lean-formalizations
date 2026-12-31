module
public import CommutingLifts.LieVerticesRelativeExact
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The finite-dimensional vector space instance
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule Geometry

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

instance spaceGeometry : Geometry (Submodule K V) where
  dim W := finrank K W
  zero := by simp
  mono := fun _ _ h => finrank_lt_finrank_of_lt h
  modular := fun x y => finrank_sup_add_finrank_inf_eq x y
  atom := by
    intro X Y hn
    obtain ⟨v,hx,hy⟩ := Set.not_subset.mp (show ¬(X : Set V) ⊆ Y from hn)
    have he : v ≠ 0 := fun h => hy (h.symm ▸ Y.zero_mem)
    exact ⟨K ∙ v,(span_singleton_le_iff_mem _ _).mpr hx,finrank_span_singleton he,
      fun h => hy ((span_singleton_le_iff_mem _ _).mp h)⟩

@[simp] theorem space_dim (U : Submodule K V) : dim U = finrank K U := rfl

theorem map_dim (e : V ≃ₗ[K] V) (U : Submodule K V) :
    dim (orderIsoMapComap e U) = dim U := by
  change finrank K (U.map e.toLinearMap) = finrank K U
  exact (U.equivMapOfInjective _ e.injective).finrank_eq.symm

/-- Dual chamber coordinates for the relative building of a finite vector space.
The subspace E is the active ambient space, and the flag avoids the subspace Y. -/
abbrev building (R : Type) [CommRing R] [Finite V] (E Y : Submodule K V) :=
  letI := Fintype.ofFinite (Submodule K V)
  St R E Y

end
end CommutingLifts.LieVertices.Relative
