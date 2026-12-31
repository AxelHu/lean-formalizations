module

public import CommutingLifts.LieVerticesLocalSplitSummand

/-!
# Equivariant endomorphisms and the endomorphism ring of the actual module
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

open Actual

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    (ρ : Representation R G A)

def endMap (u : A →ₗ[R] A) (hu : u ∈ MapLift.hom ρ ρ) :
    Module.End (MonoidAlgebra R G) ρ.asModule := by
  let v := ρ.asModuleEquiv.symm.toLinearMap.comp (u.comp ρ.asModuleEquiv.toLinearMap)
  refine ⟨v.toAddMonoidHom,?_⟩
  intro r x
  change v (r • x) = r • v x
  induction r using MonoidAlgebra.induction_on with
  | of g =>
    change ρ.asModuleEquiv.symm (u (ρ.asModuleEquiv (MonoidAlgebra.of R G g • x))) =
      MonoidAlgebra.of R G g • ρ.asModuleEquiv.symm (u (ρ.asModuleEquiv x))
    rw [ρ.asModuleEquiv_map_smul,Representation.asAlgebraHom_of,hu g,
      ρ.asModuleEquiv_symm_map_rho]
  | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
  | smul r a ha => rw [smul_assoc,smul_assoc,map_smul,ha]

theorem endMap_apply (u : A →ₗ[R] A) (hu : u ∈ MapLift.hom ρ ρ) (x : ρ.asModule) :
    ρ.asModuleEquiv (endMap ρ u hu x) = u (ρ.asModuleEquiv x) := rfl

theorem underlying_move (u : Module.End (MonoidAlgebra R G) ρ.asModule) :
    Smith.underlying ρ ρ u ∈ MapLift.hom ρ ρ :=
  (Smith.hom_fixed ρ ρ).mp (Smith.underlying_fixed ρ ρ u)

theorem alternative (h : Local ρ) (u : Module.End (MonoidAlgebra R G) ρ.asModule) :
    IsUnit u ∨ IsUnit (1-u) := by
  rw [Module.End.isUnit_iff,Module.End.isUnit_iff]
  exact h _ (underlying_move ρ u)

end
end CommutingLifts.LieVertices.LocalSplit
