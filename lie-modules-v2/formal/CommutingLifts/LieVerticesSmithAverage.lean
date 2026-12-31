module

public import CommutingLifts.LieVerticesSmithTransfer

/-!
# Equivariant averaging with an arbitrary group-algebra target

Keep the averaging sum integral. No division by the group order
occurs. This version also works when the target is a finite free
module over the group algebra.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module MonoidAlgebra Norms

variable {R G M U : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] (ρ : Representation R G M) (σ : Representation R G U)

def underlying (f : ρ.asModule →ₗ[A R G] σ.asModule) : M →ₗ[R] U :=
  σ.asModuleEquiv.toLinearMap.comp ((f.restrictScalars R).comp ρ.asModuleEquiv.symm.toLinearMap)

theorem underlying_fixed (f : ρ.asModule →ₗ[A R G] σ.asModule) :
    underlying ρ σ f ∈ fixed (ρ.linHom σ) := by
  apply (hom_fixed ρ σ).mpr
  intro g x
  change σ.asModuleEquiv (f (ρ.asModuleEquiv.symm (ρ g x))) =
    σ g (σ.asModuleEquiv (f (ρ.asModuleEquiv.symm x)))
  rw [ρ.asModuleEquiv_symm_map_rho,map_smul,σ.asModuleEquiv_map_smul,
    Representation.asAlgebraHom_of]

variable [Fintype G] {Y : Type} [AddCommGroup Y] [Module R Y]
    [Module (A R G) Y] [IsScalarTower R (A R G) Y]

def sumMap (u : M →ₗ[R] Y) : M →ₗ[R] Y where
  toFun x := ∑ g : G, of R G g • u (ρ g⁻¹ x)
  map_add' x y := by simp only [map_add,smul_add,sum_add_distrib]
  map_smul' r x := by
    simp only [map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem sumMap_move (u : M →ₗ[R] Y) (g : G) (x : M) :
    sumMap ρ u (ρ g x) = of R G g • sumMap ρ u x := by
  change ∑ a : G, of R G a • u (ρ a⁻¹ (ρ g x)) =
    of R G g • ∑ a : G, of R G a • u (ρ a⁻¹ x)
  rw [smul_sum,← Equiv.sum_comp (Equiv.mulLeft g)]
  apply sum_congr rfl
  intro a _
  simp only [Equiv.coe_mulLeft,mul_inv_rev,← mul_apply_eq_comp,← map_mul,
    mul_assoc,inv_mul_cancel,mul_one,← mul_smul]

def average (u : M →ₗ[R] Y) : ρ.asModule →ₗ[A R G] Y := by
  let f := (sumMap ρ u).comp ρ.asModuleEquiv.toLinearMap
  refine ⟨f.toAddMonoidHom,?_⟩
  intro a x
  change f (a • x) = a • f x
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change sumMap ρ u (ρ.asModuleEquiv (of R G g • x)) =
      of R G g • sumMap ρ u (ρ.asModuleEquiv x)
    rw [ρ.asModuleEquiv_map_smul,Representation.asAlgebraHom_of,sumMap_move]
  | add a b ha hb => rw [add_smul,add_smul,map_add,ha,hb]
  | smul r a ha => rw [smul_assoc,smul_assoc,map_smul,ha]

theorem average_apply (u : M →ₗ[R] Y) (x : ρ.asModule) :
    average ρ u x = ∑ g : G, of R G g • u (ρ g⁻¹ (ρ.asModuleEquiv x)) := rfl

end
end CommutingLifts.LieVertices.Smith
