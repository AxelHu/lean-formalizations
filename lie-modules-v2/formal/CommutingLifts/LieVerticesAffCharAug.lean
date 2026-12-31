module
public import CommutingLifts.LieVerticesRelativeAugmentation

/-!
# Augmentation tensors as functions of sum zero
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Relative.Coordinates TensorProduct

namespace Aug

variable {C T R A : Type} [Group C] [Fintype C] [CommRing R]
    [AddCommGroup T] [Module R T] [AddCommGroup A] [Module R A]
    (d : T ≃ₗ[R] LinearMap.ker (total R C R))

def coord (c : C) : T →ₗ[R] R :=
  (LinearMap.proj c).comp ((LinearMap.ker _).subtype.comp d.toLinearMap)

def read : T ⊗[R] A →ₗ[R] (C → A) :=
  LinearMap.pi fun c => (TensorProduct.lid R A).toLinearMap.comp
    (TensorProduct.map (coord d c) LinearMap.id)

omit [Group C] in
theorem read_pure (t : T) (a : A) (c : C) :
    read d (t ⊗ₜ[R] a) c = (d t).val c • a := by
  change TensorProduct.lid R A (TensorProduct.map (coord d c) LinearMap.id (t ⊗ₜ[R] a)) = _
  rw [TensorProduct.map_tmul,TensorProduct.lid_tmul]
  rfl

omit [Group C] in
theorem sum_read (z : T ⊗[R] A) : ∑ c, read d z c = 0 := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [sum_add_distrib,hx,hy]
  | tmul t a =>
    have h : ∑ c, (d t).val c = 0 := (d t).property
    simp only [read_pure,← sum_smul,h,zero_smul]

def diff (c : C) : T :=
  d.symm ⟨fun b => (if b = c then 1 else 0) - (if b = 1 then 1 else 0),by
    change ∑ b, ((if b = c then 1 else 0) - (if b = 1 then 1 else 0) : R) = 0
    simp [sum_sub_distrib]⟩

theorem diff_at (b c : C) :
    (d (diff d c)).val b = (if b = c then 1 else 0) - (if b = 1 then 1 else 0) := by
  rw [diff,LinearEquiv.apply_symm_apply]

theorem expand (t : T) : ∑ c, (d t).val c • diff d c = t := by
  apply d.injective
  apply Subtype.ext
  funext b
  have h : ∑ c, (d t).val c = 0 := (d t).property
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    Finset.sum_apply,Pi.smul_apply,diff_at,smul_eq_mul,mul_sub,sum_sub_distrib,← sum_mul,h,zero_mul,
    sub_zero]
  simp [mul_ite]

end Aug

end
end CommutingLifts.LieVertices.AffChar
