module
public import TriplePrice.Pencils

/-!
# All leading minors of the two contracted, normalized pencils
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Four

open Matrix
variable {K : Type*} [Field K]

def cofactor3 (M : Mat K) (j k l : Idx) :=
  (M.submatrix ![1,2,3] ![j,k,l]).det

theorem laplace4 (M : Mat K) :
    M.det = M 0 0 * cofactor3 M 1 2 3 - M 0 1 * cofactor3 M 0 2 3 +
      M 0 2 * cofactor3 M 0 1 3 - M 0 3 * cofactor3 M 0 1 2 := by
  have hs : (@Fin.succ 3) = ![1,2,3] := by funext j; fin_cases j <;> rfl
  have h0 : (0 : Idx).succAbove = ![1,2,3] := by funext j; fin_cases j <;> rfl
  have h1 : (1 : Idx).succAbove = ![0,2,3] := by funext j; fin_cases j <;> rfl
  have h2 : (2 : Idx).succAbove = ![0,1,3] := by funext j; fin_cases j <;> rfl
  have h3 : (3 : Idx).succAbove = ![0,1,2] := by funext j; fin_cases j <;> rfl
  rw [det_succ_row_zero, Fin.sum_univ_four, hs, h0, h1, h2, h3]
  simp [cofactor3]
  ring

def minors (M : Mat K) : Vec K :=
  ![M 0 0, (M.submatrix ![0,1] ![0,1]).det, (M.submatrix ![0,1,2] ![0,1,2]).det, M.det]

theorem minors_zero_integer (r : K) :
    minors (P0 r) = ![1,-r*(r+1),-2*r^3+2*r-1,-r*(r-1)*(2*r-1)] := by
  simp only [minors, laplace4, cofactor3, det_fin_two, det_fin_three, submatrix_apply]
  funext j
  fin_cases j <;> simp [P0] <;> ring

theorem minors_twist_integer (r : K) :
    minors (P2 r) = ![1,-(r^2+r+1),r*(r+1),r^2*(r+1)^2] := by
  simp only [minors, laplace4, cofactor3, det_fin_two, det_fin_three, submatrix_apply]
  funext j
  fin_cases j <;> simp [P2] <;> ring

variable [CharP K 2]
theorem minors_zero (r : K) :
    minors (P0 r) = ![1,r*(r+1),1,r*(r+1)] := by
  rw [minors_zero_integer]
  simp [CharTwo.two_eq_zero, CharTwo.neg_eq, sub_eq_add_neg]

theorem minors_twist (r : K) :
    minors (P2 r) = ![1,r^2+r+1,r*(r+1),r^2*(r+1)^2] := by
  rw [minors_twist_integer, CharTwo.neg_eq]

variable {A : Type*} [CommRing A]

theorem both_pencils (f : A →+* K) (i t : A) (hi : f i = 1)
    (ht : f t ≠ 0) (ht1 : f t + 1 ≠ 0) (ht2 : f t ^ 2 + f t + 1 ≠ 0) (j : Idx) :
    minors ((mix t (residual0 i)).map f) j ≠ 0 ∧
    minors ((mix t (residual2 i)).map f) j ≠ 0 := by
  rw [pencil_zero f i t hi, pencil_twist f i t hi, minors_zero, minors_twist]
  fin_cases j <;> simp [ht,ht1,ht2]

end TriplePrice.Four
