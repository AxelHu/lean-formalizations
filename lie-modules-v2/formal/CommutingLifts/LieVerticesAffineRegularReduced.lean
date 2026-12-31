module

public import CommutingLifts.LieVerticesAffineRegularStandard
public import CommutingLifts.LieVerticesRelativeBuildingHomology
public import CommutingLifts.LieVerticesRelativeLiteralShort

/-!
# Removing the endpoint and comparing with reduced simplicial homology
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffineRegular
noncomputable section

open Finset Relative Relative.Geometry
open scoped Classical

open Module Submodule OrderDual Relative.Primal
open scoped TensorProduct

variable (K R V : Type) [Field K] [CommRing R] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype (Space K V)]

abbrev Reduced := truncated R R (⊤ : Space K V) ⊥

variable (h : 0 < finrank K V)

def remove (h : 0 < finrank K V) : Building K R V ≃ₗ[R] Reduced K R V :=
  coneBoundary R R (by rw [Primal.dim_top]; exact h)

theorem remove_at (v : Building K R V) (s : List (Space K V)) :
    (remove K R V h v).val s = v.val (s ++ [⊤]) :=
  last_at (show Interior ⊤ ⊥ v.val from v.property) s

omit [Fintype (Space K V)] in
theorem top_ne (h : 0 < finrank K V) : (⊤ : Submodule K V) ≠ ⊥ := by
  intro he
  have hz := Submodule.finrank_eq_zero.mpr he
  rw [finrank_top] at hz
  exact h.ne' hz

/-- The ordinary building is the deleted-rank complex of the full subspace. -/
def simplicial (h : 0 < finrank K V) :
    Relative.Simplicial.reduced R R (DeletedFace (⊤ : Submodule K V)) (finrank K V - 1) ≃ₗ[R] Reduced K R V :=
  by
    have e := deletedHomology R R (top_ne K V h)
    rw [finrank_top] at e
    exact e

variable [Fintype (Space K (K × V))]

def reducedRep (h : 0 < finrank K V) : Representation R (V ≃ₗ[K] V) (Reduced K R V) :=
  reindex (remove K R V h).symm (buildingRep K R V)

theorem reduced_at (g : V ≃ₗ[K] V) (v : Reduced K R V) (a : List (Space K V)) :
    (reducedRep K R V h g v).val a = v.val (a.map (relabel g⁻¹).e) := by
  obtain ⟨u,rfl⟩ := (remove K R V h).surjective v
  change ((remove K R V h) (buildingRep K R V g
    ((remove K R V h).symm (remove K R V h u)))).val a = _
  rw [LinearEquiv.symm_apply_apply,remove_at,building_at,remove_at,List.map_append,
    List.map_cons,List.map_nil,(relabel g⁻¹).e.map_top]

def reducedBasis :
    OrbitBasis ((affineRep K R V).tprod (reducedRep K R V h).dual) :=
  (regularBasis K R V).reindexPair (LinearEquiv.refl R _) (remove K R V h)

section Prime

variable (p : ℕ) [Fact p.Prime] (U : Type) [AddCommGroup U] [Module (ZMod p) U] [Finite U]

open scoped Relative.Affine

/-- Literal positive-rank module used by the integral translation calculation. -/
def primeBasis (hu : 0 < finrank (ZMod p) U) :
    OrbitBasis (Representation.tprod
      (affineRep (ZMod p) R U : Representation R _ (Relative.Affine.M p R U))
      (reducedRep (ZMod p) R U hu :
        Representation R _ (Relative.Affine.ordinary p R U)).dual) :=
  reducedBasis (ZMod p) R U hu

end Prime

end
end CommutingLifts.LieVertices.AffineRegular
