module

public import CommutingLifts.LieVerticesLocalSplitField
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Reflection of invertibility under a local scalar extension
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalSplit
noncomputable section

open Finset Module
open scoped Classical

variable {R S A B : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module S B]
    [IsScalarTower R S B] {f : A →ₗ[R] B} (hf : IsBaseChange S f)

include hf in
theorem conjugate (u : A →ₗ[R] A) (v : B →ₗ[S] B)
    (h : ∀ x, v (f x) = f (u x)) :
    hf.equiv.toLinearMap.comp (u.baseChange S) = v.comp hf.equiv.toLinearMap := by
  apply (TensorProduct.isBaseChange R A S).algHom_ext
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.mk_apply,
    LinearMap.baseChange_tmul,LinearEquiv.coe_toLinearMap,
    IsBaseChange.equiv_tmul,IsBaseChange.equiv_tmul,one_smul,one_smul,h]

include hf in
theorem tensor_bijective (u : A →ₗ[R] A) (v : B →ₗ[S] B)
    (h : ∀ x, v (f x) = f (u x)) (hv : Function.Bijective v) :
    Function.Bijective (u.baseChange S) := by
  have he : ⇑(u.baseChange S) = hf.equiv.symm ∘ v ∘ hf.equiv := by
    funext x
    apply hf.equiv.injective
    rw [Function.comp_apply,Function.comp_apply,hf.equiv.apply_symm_apply]
    exact LinearMap.congr_fun (conjugate hf u v h) x
  rw [he]
  exact hf.equiv.symm.bijective.comp (hv.comp hf.equiv.bijective)

include hf in
theorem reflect [Free R A] [Module.Finite R A] [IsLocalHom (algebraMap R S)]
    (u : A →ₗ[R] A) (v : B →ₗ[S] B) (h : ∀ x, v (f x) = f (u x))
    (hv : Function.Bijective v) : Function.Bijective u := by
  apply (Module.End.isUnit_iff _).mp
  rw [LinearMap.isUnit_iff_isUnit_det]
  apply isUnit_of_map_unit (algebraMap R S)
  rw [← LinearMap.det_baseChange]
  exact LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).mpr (tensor_bijective hf u v h hv))

end
end CommutingLifts.LieVertices.LocalSplit
