module
public import CommutingLifts.LieVerticesMarksPartition

/-!
# Changing the realization of a restriction and reading the dimension of its local matrix algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Bundle FlagAction MulAction

namespace Marks

variable {G U K : Type} [Group G] [Fintype G] [Field K]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    {P : Subgroup G} {p : ℕ} [Fact p.Prime] [CharP K p]
    (grp : IsPGroup p G)
open Flags Flags.Symmetry Flags.Partition Source
open scoped Flags.Partition

variable {X : Type} [Fintype X] [MulAction G X]

include grp in
theorem part_value (K : Type) [Field K] [CharP K p]
    (x : X) (P : Subgroup G) :
    Value K P (part G X K)
      (finrank K (Differential.Homology (lin (FlagAction.restriction P
        (mat (Setoid X) K))))) := by
  obtain ⟨c⟩ := Partition.comparison (grp.to_subgroup P) x K
  let τ := inner (grp.to_subgroup P) (d := mat (Setoid X) K)
    (Symmetry.matrix (G := G) K) (square K _ _)
  let : FiniteDimensional K τ.asModule :=
    Module.Finite.of_injective τ.asModuleEquiv.toLinearMap τ.asModuleEquiv.injective
  exact value c.iso τ.asModuleEquiv.finrank_eq

variable {M N : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K P) M]
    [IsScalarTower K (MonoidAlgebra K P) M] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K P) N] [IsScalarTower K (MonoidAlgebra K P) N]

def matchRestriction (r : Restriction K P U M) (s : Restriction K P U N) :
    M ≃ₗ[MonoidAlgebra K P] N :=
  let f := r.iso.trans s.iso.symm
  { f.toAddEquiv with
    map_smul' := linear_of_generators f.toLinearMap (by
      intro g v
      change s.iso.symm (r.iso (MonoidAlgebra.of K P g • v)) =
        MonoidAlgebra.of K P g • s.iso.symm (r.iso v)
      rw [r.equivariant,s.back]) }

end Marks

end LieVertices

end
end CommutingLifts
