module
public import CommutingLifts.LieVerticesAffCharAug

/-!
# Exactness and naturality of augmentation tensors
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

def recover : (C → A) →ₗ[R] T ⊗[R] A :=
  ∑ c, (TensorProduct.mk R T A (diff d c)).comp (LinearMap.proj c)

theorem recover_at (u : C → A) : recover d u = ∑ c, diff d c ⊗ₜ[R] u c := by
  rw [recover,LinearMap.sum_apply]
  rfl

theorem recover_read (z : T ⊗[R] A) : recover d (read d z) = z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul t a =>
    simp only [recover_at,read_pure,← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,expand]

theorem injective : Function.Injective (read (A := A) d) :=
  Function.LeftInverse.injective (recover_read d)

theorem read_recover (u : C → A) (hu : ∑ c, u c = 0) : read d (recover d u) = u := by
  funext b
  simp only [recover_at,map_sum,Finset.sum_apply,read_pure,diff_at,sub_smul,sum_sub_distrib,
    ← smul_sum,hu,smul_zero,sub_zero]
  simp [ite_smul]

omit [Group C] in
theorem natural (f : T →ₗ[R] T) (j : A →ₗ[R] A) (b c : C)
    (hf : ∀ t, (d (f t)).val b = (d t).val c) (z : T ⊗[R] A) :
    read d (TensorProduct.map f j z) b = j (read d z c) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]
  | tmul t a => rw [TensorProduct.map_tmul,read_pure,hf,read_pure,map_smul]

end Aug

end
end CommutingLifts.LieVertices.AffChar
