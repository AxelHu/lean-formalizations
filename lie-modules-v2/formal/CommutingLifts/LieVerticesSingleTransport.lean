module
public import CommutingLifts.LieVerticesIntegralDecomposition
public import CommutingLifts.LieVerticesLocalSplitBounded

/-!
# Transporting indecomposability between the two function conventions for induction.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module Smith
namespace LieLattice

variable {G K : Type} [Group G] [Field K] {P : Subgroup G}

theorem single_iso {R U V : Type} [Ring R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (e : U ≃ₗ[R] V) (h : Indecomposable R U) :
    Indecomposable R V := by
  have hp := primitive_map e.conjRingEquiv (primitive_one_iff.mpr h)
  rw [map_one] at hp
  exact primitive_one_iff.mp hp

theorem from_whole {U V : Type} [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K G) U] [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] (σ : Representation K P V)
    (hw : Marks.Whole K P U σ.asModule)
    (hi : Indecomposable (MonoidAlgebra K G) U) :
    Indecomposable (MonoidAlgebra K G) (Norms.act σ).asModule := by
  obtain ⟨e,he⟩ := hw
  let t := ((e.trans (invert σ)).trans (Norms.act σ).asModuleEquiv.symm)
  refine single_iso (R := MonoidAlgebra K G) (U := U) (V := (Norms.act σ).asModule) ({ t.toAddEquiv with
    map_smul' := linear_of_generators (K := K) (G := G) (M := U)
      (N := (Norms.act σ).asModule) t.toLinearMap ?_ } :
    U ≃ₗ[MonoidAlgebra K G] (Norms.act σ).asModule) hi
  intro g x
  change (Norms.act σ).asModuleEquiv.symm (invert σ (e (MonoidAlgebra.of K G g • x))) =
    MonoidAlgebra.of K G g • (Norms.act σ).asModuleEquiv.symm (invert σ (e x))
  rw [he,invert_shift,Representation.asModuleEquiv_symm_map_rho]

theorem single_coefficients {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] {ρ : Representation K P V} {σ : Representation K P W}
    (e : V ≃ₗ[K] W) (he : ∀ g x, e (ρ g x) = σ g (e x))
    (h : Indecomposable (MonoidAlgebra K G) (Norms.act ρ).asModule) :
    Indecomposable (MonoidAlgebra K G) (Norms.act σ).asModule := by
  obtain ⟨t⟩ := Move.equivModule (Norms.act ρ) (Norms.act σ) (convertInd e he)
    (fun g x => (convert_move e he g x).symm)
  exact single_iso (R := MonoidAlgebra K G) (U := (Norms.act ρ).asModule)
    (V := (Norms.act σ).asModule) t h

end LieLattice

end LieVertices

end
end CommutingLifts
