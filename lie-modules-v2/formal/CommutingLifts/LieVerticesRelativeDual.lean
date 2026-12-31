module
public import CommutingLifts.LieVerticesRelativeSubspaces
public import CommutingLifts.LieVerticesRelativeTensor
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Descending flags in the original space, via the annihilator order isomorphism
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module OrderDual Geometry

open scoped TensorProduct

@[instance_reducible] def transferGeometry {P Q : Type} [Lattice P] [OrderBot P] [Lattice Q] [OrderBot Q]
    [Geometry Q] (e : P ≃o Q) : Geometry P where
  dim x := dim (e x)
  zero := by rw [map_bot,Geometry.zero]
  mono := fun _ _ h => Geometry.mono (e.lt_iff_lt.mpr h)
  modular x y := by rw [map_sup,map_inf,Geometry.modular]
  atom := by
    intro x y hn
    obtain ⟨a,hle,hd,hne⟩ := Geometry.atom (show ¬ e x ≤ e y from
      fun h => hn (e.le_iff_le.mp h))
    obtain ⟨b,rfl⟩ := e.surjective a
    exact ⟨b,e.le_iff_le.mp hle,hd,fun h => hne (e.le_iff_le.mpr h)⟩

namespace Primal

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Space (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  (Submodule K V)ᵒᵈ

def ann (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Space K V ≃o Submodule K (Dual K V) :=
  Subspace.orderIsoFiniteDimensional.dual

instance descendingGeometry : Geometry (Space K V) :=
  transferGeometry (ann K V)

theorem dim_add (X : Submodule K V) : finrank K X + dim (toDual X) = finrank K V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq X

theorem dual_dim (X : Submodule K V) : dim (toDual X) = finrank K V - finrank K X := by
  have := dim_add X
  omega

theorem dim_top (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    dim (⊤ : Space K V) = finrank K V := by
  change dim (toDual (⊥ : Submodule K V)) = _
  rw [dual_dim]; simp

theorem dim_map (e : V ≃ₗ[K] V) (X : Space K V) :
    dim ((Submodule.orderIsoMapComap e).dual X) = dim X := by
  let U := ofDual X
  change dim (toDual (U.map e.toLinearMap)) = dim (toDual U)
  rw [dual_dim,dual_dim,(U.equivMapOfInjective _ e.injective).finrank_eq]

theorem cut_of_line {U : Submodule K V} (hu : finrank K U = 1) :
    Cut (⊤ : Space K V) (toDual U) :=
  ⟨le_top,by rw [dim_top]; have := dim_add U; omega⟩

theorem chamber_length {D : Submodule K V} {a : List (Space K V)}
    (ha : Chamber ⊤ (toDual D) a) : a.length = finrank K D := by
  have := ha.length
  rw [dim_top] at this
  have := dim_add D
  omega

theorem chamber_member {D : Submodule K V} {a : List (Space K V)}
    (ha : Chamber ⊤ (toDual D) a) {X : Space K V} (hx : X ∈ a) :
    ofDual X ⊔ D = ⊤ := by
  change X ⊓ toDual D = ⊥
  exact le_bot_iff.mp ((inf_le_inf_right _ (ha.walk.bounds hx).2).trans
    (ha.walk.end_good (by simp)).le)

abbrev relative (R : Type) [CommRing R] [Fintype (Space K V)] (D : Submodule K V) :=
  St R (⊤ : Space K V) (toDual D)

abbrev quotient (R : Type) [CommRing R] [Fintype (Space K V)] (U D : Submodule K V) :=
  St R (toDual U) (toDual D)

def joinPrimal (R : Type) [CommRing R] [Fintype (Space K V)] {U D : Submodule K V}
    (hu : U ≤ D) :
    relative R D ≃ₗ[R] (quotient R U D) ⊗[R] (relative R U) :=
  joinTensor R (show toDual D ≤ toDual U from hu) le_top

end Primal

end
end CommutingLifts.LieVertices.Relative
