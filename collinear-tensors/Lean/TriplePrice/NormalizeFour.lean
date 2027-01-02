module
public import TriplePrice.FourthRoot
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The two normalized matrix pencils

Both changes of coordinates are unimodular. The same diagonal occurs on
the left and right of each integral slice. The odd correction is verified
after clearing a factor of i-1 on each side.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Four

open Matrix
variable {A : Type*} [CommRing A]

theorem det_newton (i : A) : (newton i).det = 1 := by
  have h : (newton i).IsLowerTriangular := by
    intro k j hkj
    change k < j at hkj
    fin_cases k <;> fin_cases j <;> first | rfl | exact False.elim ((not_lt_of_ge (by decide)) hkj)
  rw [det_of_isLowerTriangular _ h]
  apply Finset.prod_eq_one
  intro k _
  fin_cases k <;> rfl

theorem det_delta : (delta : Mat A).det = 1 := by
  have h : (delta : Mat A).IsLowerTriangular := by
    intro k j hkj
    change k < j at hkj
    fin_cases k <;> fin_cases j <;> first | rfl | exact False.elim ((not_lt_of_ge (by decide)) hkj)
  rw [det_of_isLowerTriangular _ h]
  apply Finset.prod_eq_one
  intro k _
  fin_cases k <;> rfl

def surround (d : Vec A) (M : Mat A) : Mat A := of fun j k => d j * M j k * d k

theorem surround_diag (d : Vec A) (M : Mat A) :
    surround d M = diagonal d * M * diagonal d := by
  ext j k
  simp [surround, mul_diagonal, diagonal_mul]

def residual0 (i : A) (y : Idx) : Mat A := vecMulVec (low i y) (low i y)

def residual2 (i : A) (y : Idx) : Mat A :=
  vecMulVec (plain i y) (plain i y) - i • vecMulVec (extra i y) (extra i y)

theorem path_normal (i : A) (hi : i^2 = -1) (y : Idx) :
    newton i * path i y * (newton i)ᵀ = surround (pathDiag i) (residual0 i y) := by
  rw [path, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, newton_fourier i hi]
  ext j k
  simp only [surround, of_apply, residual0, vecMulVec_apply, scale]
  ring

theorem twist_normal (i : A) (hi : i^2 = -1) (y : Idx) :
    delta * twist i y * deltaᵀ = surround (twistDiag i) (residual2 i y) := by
  rw [twist, path, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose, delta_fourier i hi,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  ext j k
  change (scale (twistDiag i) (plain i y) j * scale (twistDiag i) (plain i y) k) -
    2 * ((delta *ᵥ oddPart i y) j * (delta *ᵥ oddPart i y) k) =
    twistDiag i j * (plain i y j * plain i y k - i * (extra i y j * extra i y k)) *
    twistDiag i k
  have hsc (j : Idx) : (i-1) * (delta *ᵥ oddPart i y) j = twistDiag i j * extra i y j :=
    congrFun (delta_odd i hi y) j
  have h2 : i*(i-1)^2 = 2 := by linear_combination (i-2)*hi
  have correction : 2 * ((delta *ᵥ oddPart i y) j * (delta *ᵥ oddPart i y) k) =
      i * (twistDiag i j * extra i y j) * (twistDiag i k * extra i y k) := by
    rw [← hsc j, ← hsc k, ← h2]
    ring
  rw [correction]
  simp only [scale]
  ring

end TriplePrice.Four
