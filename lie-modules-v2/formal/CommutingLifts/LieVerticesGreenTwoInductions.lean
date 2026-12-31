module
public import CommutingLifts.LieVerticesGreenApply
public import CommutingLifts.LieVerticesGreenOutcome

/-!
# Identify the two convolution projectors with the two full induction modules.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

variable (A : InducedCorner.Data K P H S D T) (h : H ≤ NormGroup P)

instance inducedGroup : AddCommGroup (inducedRep K P S).asModule := inferInstance

abbrev forwardRep := inducedRep K H A.tensorRep.asModule
abbrev localInduced := inducedRep K (H.subgroupOf (N P)) (A.localRep h).asModule

variable (M) [Fintype D] [DecidableEq D]


theorem forward_model :
    ∃ t : Retract (MonoidAlgebra K G) B (forwardRep A).asModule, t.projector = full M A := by
  apply recognized _ (full_idem M A) ((originalEquiv M A).trans (forwardRep A).asModuleEquiv.symm)
  intro g x y hy
  change (forwardRep A).asModuleEquiv.symm (originalEquiv M A y) = _
  rw [original_move M A g x y hy]
  exact (forwardRep A).asModuleEquiv_symm_map_rho g (originalEquiv M A x)

theorem supported_model :
    ∃ t : Retract (MonoidAlgebra K (N P)) (Restriction.restrict K (N P) B) (localInduced A h).asModule,
      changeAmbient K (N P) B t.projector = near M A h := by
  apply on_subgroup (Restriction.canonical K (N P) B) _ (near_idem M A h)
    ((supportedEquiv M A h).trans (localInduced A h).asModuleEquiv.symm)
  intro g x y hy
  change (localInduced A h).asModuleEquiv.symm (supportedEquiv M A h y) = _
  rw [supported_move M A h g x y hy]
  exact (localInduced A h).asModuleEquiv_symm_map_rho g (supportedEquiv M A h x)

variable [Fintype G] [FiniteDimensional K M] [FiniteDimensional K S]
    {U : Type} [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

theorem actual_pair (r : Retract (MonoidAlgebra K G) B U)
    (pair : Pair P r.projector (near M A h) (full M A)) :
    Outcome K P U (localInduced A h).asModule (forwardRep A).asModule := by
  obtain ⟨s,hs⟩ := forward_model M A
  obtain ⟨t,ht⟩ := supported_model M A h
  apply outcome P r s t
  rw [ht,hs]
  exact pair

end Green

end LieVertices

end
end CommutingLifts
