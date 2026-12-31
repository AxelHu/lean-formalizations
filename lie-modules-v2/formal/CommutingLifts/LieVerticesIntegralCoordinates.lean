module
public import CommutingLifts.LieVerticesIntegralLieMaps
public import CommutingLifts.LieVerticesHigherComponents

/-!
# Orthogonal idempotent coordinates and inversion between the two induction models.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace LieLattice
variable {K G M I : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype I]

def partsEquiv (d : Parts K G M I) : M ≃ₗ[MonoidAlgebra K G] ((i : I) → d.summand i) where
  toFun x i := (d.summandRet i).r x
  invFun y := ∑ i, (d.summandRet i).i (y i)
  left_inv x := by
    have ht : ∑ i, asLinear (d.p i) = (1 : End (MonoidAlgebra K G) M) := by
      change ∑ i, (invariantEquiv K G M).symm (d.p i) = _
      rw [← map_sum,d.total,map_one]
    change ∑ i, asLinear (d.p i) x = x
    rw [← LinearMap.sum_apply,ht]
    rfl
  right_inv y := by
    funext i
    change (d.summandRet i).r (∑ j, (d.summandRet j).i (y j)) = _
    rw [map_sum, sum_eq_single i]
    · exact (d.summandRet i).left _
    · exact fun j _ h => d.cross h.symm _
    · simp
  map_add' x y := funext fun i => map_add (d.summandRet i).r x y
  map_smul' z x := funext fun i => map_smul (d.summandRet i).r z x

variable {P : Subgroup G} {V : Type} [AddCommGroup V] [Module K V]
    (σ : Representation K P V)

def invert : indSpace K P σ.asModule ≃ₗ[K] Norms.induced σ where
  toFun f := ⟨fun g => σ.asModuleEquiv (f.val g⁻¹), by
    intro h g
    change σ.asModuleEquiv (f.val (h.val * g)⁻¹) = _
    rw [mul_inv_rev,show h.val⁻¹ = (h⁻¹ : P).val from rfl, f.property, inv_inv,
      Source.equiv_apply]⟩
  invFun f := ⟨fun g => σ.asModuleEquiv.symm (f.val g⁻¹), by
    intro g h
    change σ.asModuleEquiv.symm (f.val (g * h.val)⁻¹) = _
    rw [mul_inv_rev,show h.val⁻¹ = (h⁻¹ : P).val from rfl, f.property,
      Representation.asModuleEquiv_symm_map_rho]⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    change σ.asModuleEquiv.symm (σ.asModuleEquiv (f.val g⁻¹⁻¹)) = _
    rw [inv_inv,LinearEquiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    funext g
    change σ.asModuleEquiv (σ.asModuleEquiv.symm (f.val g⁻¹⁻¹)) = _
    rw [inv_inv,LinearEquiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem invert_shift (g : G) (x : indSpace K P σ.asModule) :
    invert σ (Actual.shift g x) = Norms.act σ g (invert σ x) := by
  apply Subtype.ext
  funext t
  change σ.asModuleEquiv (x.val (g⁻¹ * t⁻¹)) = σ.asModuleEquiv (x.val (t*g)⁻¹)
  rw [mul_inv_rev]

end LieLattice

end LieVertices

end
end CommutingLifts
