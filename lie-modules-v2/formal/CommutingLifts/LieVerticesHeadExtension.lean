module
public import CommutingLifts.LieVerticesHeadCoordinates

/-!
# Head coordinates give exactly the maps that extend past an embedding in the regular representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Actual.Parts

open Module MonoidAlgebra

variable {K G D P M ι : Type} [Field K] [Group G]
    [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K G) D]
    [IsScalarTower K (MonoidAlgebra K G) D]
    [AddCommGroup P] [Module (MonoidAlgebra K G) P]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype ι]

local notation "A" => MonoidAlgebra K G

variable (d : Parts K G M ι) {f : P →ₗ[MonoidAlgebra K G] D} (c : Head.Cover f)

include c in
theorem independent [IsSimpleModule A D] (b b' : d.Copies P → K) (h : d.assemble f b = d.assemble f b') :
    b = b' := by
  funext j
  obtain ⟨a,ha⟩ := @exists_ne D (IsSimpleModule.nontrivial A D) 0
  obtain ⟨p,rfl⟩ := c.onto a
  have he := LinearMap.congr_fun h ((d.summandRet j.val).i ((d.copyIso j).symm p))
  rw [d.own,d.own,LinearEquiv.apply_symm_apply] at he
  exact (smul_left_injective K ha) he

include c in
theorem extend_coordinates [Fintype G] [Module K P] [IsScalarTower K A P]
    (i : M →ₗ[A] A) (hi : Function.Injective i) (b : d.Copies P → K) :
    ∃ y : D, ∀ x, d.assemble f b x = i x • y := by
  have he (j : d.Copies P) : ∃ y : D, ∀ x, d.coordinate f j x = i x • y := by
    obtain ⟨r,hr⟩ := projective_extend i hi c.projective
      ((d.copyIso j).toLinearMap.comp (d.summandRet j.val).r)
    refine ⟨f (r 1),fun x => ?_⟩
    have ht : r (i x) = i x • r 1 := (congrArg r (mul_one (i x)).symm).trans (map_smul r _ _)
    rw [← map_smul,← ht,hr]
    rfl
  choose y hy using he
  refine ⟨∑ j, b j • y j, fun x => ?_⟩
  rw [assemble,LinearMap.sum_apply,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply,hy,smul_comm]

variable [IsSimpleModule (MonoidAlgebra K G) D]

omit [IsScalarTower K A D] in
include c in
theorem scalar_at_copy (split : ∀ h : End A D, ∃ a : K, ∀ y, h y = a • y)
    (g : M →ₗ[A] D) (j : d.Copies P) :
    ∃ a : K, ∀ x, g ((d.summandRet j.val).i x) = a • f (d.copyIso j x) := by
  let u := (g.comp (d.summandRet j.val).i).comp (d.copyIso j).symm.toLinearMap
  obtain ⟨h,hh⟩ := Head.factor c u
  obtain ⟨a,ha⟩ := split h
  refine ⟨a,fun x => ?_⟩
  have e := hh (d.copyIso j x)
  simpa only [u,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,ha] using e

include c in
theorem all_coordinates (split : ∀ h : End A D, ∃ a : K, ∀ y, h y = a • y)
    (i : M →ₗ[A] A) (y : D) :
    ∃ b : d.Copies P → K, ∀ x, d.assemble f b x = i x • y := by
  let g := (LinearMap.toSpanSingleton A D y).comp i
  choose b hb using d.scalar_at_copy c split g
  refine ⟨b,?_⟩
  suffices d.assemble f b = g from fun x => LinearMap.congr_fun this x
  apply d.ext_by_parts
  intro j x
  by_cases h : Nonempty (d.summand j ≃ₗ[A] P)
  · let k : d.Copies P := ⟨j,h⟩
    exact (d.own f b k x).trans (hb k x).symm
  · rw [d.other f b h]
    have hz : (LinearMap.toSpanSingleton A D y).comp (i.comp (d.summandRet j).i) = 0 :=
      by_contra fun hn => h (Head.restriction c (d.indecomp j) _ _ hn)
    exact (LinearMap.congr_fun hz x).symm

end Actual.Parts

end LieVertices

end
end CommutingLifts
