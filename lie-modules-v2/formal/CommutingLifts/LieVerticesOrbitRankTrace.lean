module
public import CommutingLifts.LieVerticesTraceRankTrace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The trace of a two-sided operator on a matrix algebra.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module LinearMap
namespace OrbitRank

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

def matrixBasis {I : Type} [Fintype I] [DecidableEq I] :
    Basis (I × I) K (Matrix I I K) :=
  (Pi.basisFun K (I × I)).map
    { toFun := fun f => Matrix.of fun i j => f (i, j)
      invFun := fun m i => m i.1 i.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem matrix_basis {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    matrixBasis (K := K) (i,j) = Matrix.single i j 1 := by
  ext k l
  unfold matrixBasis
  rw [Basis.map_apply]
  change Pi.basisFun K (I × I) (i,j) (k,l) = _
  simp [Pi.basisFun_apply, Pi.single_apply, Matrix.single_apply, eq_comm]

theorem matrix_repr {I : Type} [Fintype I] [DecidableEq I]
    (f : Matrix I I K) (i j : I) :
    matrixBasis.repr f (i,j) = f i j := by
  unfold matrixBasis
  rw [Basis.map_repr]
  exact Pi.basisFun_repr _ _ _ _

theorem trace_sandwich [FiniteDimensional K V] (f : End K V →ₗ[K] End K V)
    (a c : End K V) (h : ∀ u, f u = a * u * c) :
    trace K _ f = trace K V a * trace K V c := by
  let b := Module.finBasis K V
  let e := LinearMap.toMatrix b b
  let B := matrixBasis.map e.symm
  rw [trace_eq_matrix_trace K B, trace_eq_matrix_trace K b a, trace_eq_matrix_trace K b c]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, h]
  unfold B
  rw [Basis.map_apply, matrix_basis, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, matrix_repr]
  unfold e
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

end OrbitRank

end LieVertices

end
end CommutingLifts
