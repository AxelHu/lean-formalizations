module
public import CommutingLifts.LieVerticesHomologyLabel
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Pure tensors in the coordinates of a product set
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Matrix
open scoped TensorProduct Kronecker

namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y]

def grid (X Y K : Type) [Field K] [Fintype X] [Fintype Y] :
    ((X → K) ⊗[K] (Y → K)) ≃ₗ[K] (X × Y → K) :=
  (TensorProduct.comm K _ _).trans <|
    (TensorProduct.piScalarRight K K _ _).trans (LinearEquiv.curry K K _ _).symm

def pure (v : X → K) (u : Y → K) := grid X Y K (v ⊗ₜ[K] u)

theorem at_pair (v : X → K) (u : Y → K) (x : X) (y : Y) :
    pure v u (x,y) = v x * u y := by
  simp only [pure,grid,LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  rfl

@[simp] theorem left_zero (u : Y → K) : pure (0 : X → K) u = 0 := by
  rw [pure,TensorProduct.zero_tmul,map_zero]

@[simp] theorem right_zero (v : X → K) : pure v (0 : Y → K) = 0 := by
  rw [pure,TensorProduct.tmul_zero,map_zero]

theorem distribute (a : Matrix X X K) (b : Matrix Y Y K) (v : X → K) (u : Y → K) :
    (a ⊗ₖ b) *ᵥ pure v u = pure (a *ᵥ v) (b *ᵥ u) := by
  funext ⟨x,y⟩
  rw [at_pair]
  change (∑ j, (a ⊗ₖ b) (x,y) j * pure v u j) =
    (∑ i, a x i * v i) * ∑ j, b y j * u j
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [at_pair,kronecker_apply,mul_mul_mul_comm]

theorem induction {C : Type} [AddCommGroup C] [Module K C]
    {f g : (X × Y → K) →ₗ[K] C} (h : ∀ v u, f (pure v u) = g (pure v u)) : f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨t,rfl⟩ := (grid X Y K).surjective z
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]

end Box

end LieVertices

end
end CommutingLifts
