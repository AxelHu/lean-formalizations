module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Coordinate matrices of a spanning family and an algebra action
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Polytabloid
noncomputable section

open Module Finset
open scoped Matrix
open scoped Classical

variable {K R M X I : Type} [Field K] [Ring R] [Algebra K R]
  [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
  [Fintype X] [Fintype I]
  (c : M ≃ₗ[K] (X → K)) {S : Submodule R M} (v : I → S)

/-- The columns need not be independent. -/
def columns : Matrix X I K := Matrix.of fun x i => c (v i).val x

omit [Fintype X] in
theorem columns_mulVec (z : I → K) :
    (columns c v).mulVec z = c (Fintype.linearCombination K v z).val := by
  funext x
  simp only [columns, Matrix.mulVec, Matrix.of_apply, dotProduct,
    Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm (c (v i).val x) (z i)

omit [Fintype I] in
theorem transpose_zero_iff (hv : Submodule.span K (Set.range v) = ⊤) (w : X → K) :
    (columns c v)ᵀ.mulVec w = 0 ↔ ∀ y : S, c y.val ⬝ᵥ w = 0 := by
  constructor
  · intro h y
    have hy : y ∈ Submodule.span K (Set.range v) := hv.symm ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact congrFun h i
    | zero => simp
    | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
    | smul a x _ hx => simp [smul_dotProduct, hx]
  · exact fun h => funext fun i => h (v i)

variable [DecidableEq X]

/-- The matrix of the actual algebra action in the chosen coordinates. -/
def actionMatrix (R : Type) [Ring R] [Algebra K R] [Module R M] [IsScalarTower K R M] :
    R →ₐ[K] Matrix X X K :=
  LinearMap.toMatrixAlgEquiv'.toAlgHom.comp
    ((c.conjAlgEquiv K).toAlgHom.comp (Algebra.lsmul K K M))

theorem action_mulVec (a : R) (y : M) :
    (actionMatrix c R a).mulVec (c y) = c (a • y) := by
  change (LinearMap.toMatrix' (c.conj (Algebra.lsmul K K M a))).mulVec (c y) = _
  rw [LinearMap.toMatrix'_mulVec, LinearEquiv.conj_apply_apply, c.symm_apply_apply]
  rfl

end
end CommutingLifts.LieVertices.Polytabloid
