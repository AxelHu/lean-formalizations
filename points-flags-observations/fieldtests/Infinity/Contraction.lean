import Infinity.Increment
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Trace contraction and equivariance for the exterior representation -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity

section Action

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

theorem shifted (n : ℕ) (x y : I → ℝ) :
    compound n (1 + vecMulVec x y) = 1 + jet n x y := by
  rw [jet,add_sub_cancel]

theorem same_row (n : ℕ) (x y z : I → ℝ) :
    jet n x y * jet n z y = (y ⬝ᵥ z) • jet n x y := by
  have h : (1 + vecMulVec x y) * (1 + vecMulVec z y) =
      1 + vecMulVec (x + z + (y ⬝ᵥ z) • x) y := by
    rw [mul_add,mul_one,add_mul,one_mul,vecMulVec_mul_vecMulVec,
      add_vecMulVec,add_vecMulVec,vecMulVec_smul,smul_vecMulVec]
    abel
  have hh := congrArg (compound n) h
  rw [compound_mul,shifted,shifted,shifted,jet_left_add,jet_left_add,jet_left_scale,
    mul_add,mul_one,add_mul,one_mul] at hh
  apply add_left_cancel (a := 1 + (jet n x y + jet n z y))
  convert hh using 1 <;> abel

theorem same_column (n : ℕ) (x y z : I → ℝ) :
    jet n x y * jet n x z = (y ⬝ᵥ x) • jet n x z := by
  have h : (1 + vecMulVec x y) * (1 + vecMulVec x z) =
      1 + vecMulVec x (y + z + (y ⬝ᵥ x) • z) := by
    rw [mul_add,mul_one,add_mul,one_mul,vecMulVec_mul_vecMulVec,
      vecMulVec_add,vecMulVec_add]
    abel
  have hh := congrArg (compound n) h
  rw [compound_mul,shifted,shifted,shifted,jet_right_add,jet_right_add,jet_right_scale,
    mul_add,mul_one,add_mul,one_mul] at hh
  apply add_left_cancel (a := 1 + (jet n x y + jet n x z))
  convert hh using 1 <;> abel

theorem intertwine (n : ℕ) (M : Square I) (x y : I → ℝ) :
    jet n (M *ᵥ x) y * compound n M = compound n M * jet n x (y ᵥ* M) := by
  have h : (1 + vecMulVec (M *ᵥ x) y) * M = M * (1 + vecMulVec x (y ᵥ* M)) := by
    rw [add_mul,mul_add,one_mul,mul_one,vecMulVec_mul,mul_vecMulVec]
  rw [jet,jet,sub_mul,mul_sub,← compound_mul,← compound_mul,h,one_mul,mul_one]

end Action

section Pair

open Matrix
open LocalTest.Masked.Atlas LocalTest.Masked.Typical

variable {I : Type*} [Fintype I] [LinearOrder I] {n : ℕ}

/-- Trace against rank-one increments, with the second variable dual. -/
def pairing (U : Square (Grade I n)) (x : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun y := trace (U * jet n x y)
  map_add' y z := by rw [jet_right_add,mul_add,trace_add]
  map_smul' b y := by rw [jet_right_scale,Matrix.mul_smul,trace_smul]; rfl

def contraction (U : Square (Grade I n)) : Module.End ℝ (I → ℝ) where
  toFun x i := trace (U * jet n x (coord i))
  map_add' x z := by
    ext i
    simp only [Pi.add_apply,jet_left_add,mul_add,trace_add]
  map_smul' b x := by
    ext i
    rw [jet_left_scale,Matrix.mul_smul,trace_smul]
    rfl

theorem read_contraction (U : Square (Grade I n)) (x y : I → ℝ) :
    y ⬝ᵥ contraction U x = trace (U * jet n x y) := by
  have h : (∑ i : I, y i • coord i) = y := by
    ext j
    simp [Finset.sum_apply,at_coord]
  change _ = pairing U x y
  conv_rhs => rw [← h,map_sum]
  simp only [map_smul,smul_eq_mul,dotProduct]
  rfl

theorem diagonal_sum (U : Square (Grade I n)) :
    ∑ i : I, contraction U (coord i) i = (n:ℝ) * trace U := by
  change ∑ i : I, trace (U * jet n (coord i) (coord i)) = _
  rw [← trace_sum,← Matrix.mul_sum,euler,Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul]

theorem natural (U V : Square (Grade I n)) (P : Basis I)
    (h : V * compound n P.val = compound n P.val * U) (x : I → ℝ) :
    contraction V (P.val *ᵥ x) = P.val *ᵥ contraction U x := by
  let C := exterior n P
  have hp (y : I → ℝ) : y ⬝ᵥ contraction V (P.val *ᵥ x) = y ⬝ᵥ P.val *ᵥ contraction U x := by
    rw [dotProduct_mulVec,read_contraction,read_contraction]
    have he : V * jet n (P.val *ᵥ x) y * C.val =
        C.val * (U * jet n x (y ᵥ* P.val)) := by
      change _ * compound n P.val = compound n P.val * _
      rw [mul_assoc,intertwine,← mul_assoc,h,mul_assoc]
    have hw := congrArg (fun T => trace (T * (C⁻¹ : Basis _).val)) he
    dsimp only at hw
    rw [mul_assoc _ C.val,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one,
      trace_mul_cycle,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul] at hw
    exact hw
  ext i
  simpa [coord] using hp (coord i)

end Pair

end LocalTest.Masked.Infinity
end
