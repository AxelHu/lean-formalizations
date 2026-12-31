module
public import CommutingLifts.LieVerticesMarksInduction

/-!
# All summands of the partition representation on restriction to a p-group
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

omit [Fintype G] in
theorem part_restriction (P : Subgroup G) (K : Type) [Field K] (X : Type)
    [Fintype X] [MulAction G X] :
    Nonempty (Restriction K P (part G X K) (part P X K)) := by
  let a := up G (Setoid X) K
  let b := up P (Setoid X) K
  refine ⟨b.rep.asModuleEquiv.trans a.rep.asModuleEquiv.symm,?_⟩
  intro g x
  change a.rep.asModuleEquiv.symm (b.rep.asModuleEquiv (MonoidAlgebra.of K P g • x)) = _
  rw [equiv_apply]
  exact a.rep.asModuleEquiv_symm_map_rho g.val (b.rep.asModuleEquiv x)

include grp in
theorem supported [FaithfulSMul G X] (x : X)
    (r : Retract (MonoidAlgebra K G) (part G X K) U)
    (hi : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U) :
    Supported P X p := by
  by_contra ne
  let ρ := (up G (Setoid X) K).rep
  let : FiniteDimensional K (part G X K) :=
    Module.Finite.of_injective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
  let : StablePowers (End K (part G X K)) := StablePowers.finite_dimension K _
  obtain ⟨c⟩ := Partition.comparison (grp.to_subgroup P) x K
  let τ := inner (grp.to_subgroup P) (d := mat (Setoid X) K) (Symmetry.matrix (G := G) K) (square K _ _)
  let := Partition.vanishes (grp.to_subgroup P) x K ne
  let : Subsingleton τ.asModule := τ.asModuleEquiv.injective.subsingleton
  let : Subsingleton (Brauer P (End K (part G X K))) := c.iso.injective.subsingleton
  exact ((r.vertex hi P).mp hv).nonzero r.projector_idem
    (Subtype.ext (Subsingleton.elim _ _))

include grp in
theorem part_induction [FaithfulSMul G X] (x : X)
    (r : Retract (MonoidAlgebra K G) (part G X K) U)
    (hi : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U) :
    Supported P X p ∧ ∃ h : Elementary P p, InInduction K P U (h.affine K) := by
  have hs := supported grp x r hi hv
  let h : Elementary P p := ⟨hs.1,hs.2.1⟩
  obtain ⟨a⟩ := part_restriction P K X
  let c := Restriction.canonical K P U
  let ρ := (up G (Setoid X) K).rep
  let : FiniteDimensional K (part G X K) :=
    Module.Finite.of_injective ρ.asModuleEquiv.toLinearMap ρ.asModuleEquiv.injective
  let : FiniteDimensional K U := Module.Finite.of_injective (r.i.restrictScalars K)
    (Function.LeftInverse.injective r.left)
  let : FiniteDimensional K (Restriction.restrict K P U) := Module.Finite.of_injective
    c.iso.toLinearMap c.iso.injective
  refine ⟨hs,h,(c.named ?_ hi hv).2⟩
  intro W t hw ht
  exact h.identify K x hs.2.2 ((a.take c r).comp t) hw ht

end Marks

end LieVertices

end
end CommutingLifts
