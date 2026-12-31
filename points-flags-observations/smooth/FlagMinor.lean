import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Smooth
open Matrix Finset

/-! The evaluation form of the simple-root coefficient in §4.
The row selection has already been made. The columns are arbitrary
distinct columns, so their enumeration does not create a sign. -/

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

abbrev Lower (ι : Type*) [LT ι] := {p : ι × ι // p.2 < p.1}

def chart (s : ι → ℝ) (x : Lower ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b =>
    if h : b < a then s a / s b * x ⟨(a,b), h⟩
    else if a = b then 1 else 0

def cols {R : Type*} (P : Matrix κ ι R) (J : κ → ι) : Matrix κ κ R :=
  P.submatrix id J

def read (P : Matrix κ ι ℝ) (s : ι → ℝ) (J : κ → ι) (x : Lower ι → ℝ) : ℝ :=
  (cols (P * chart s x) J).det

def axis (b a : ι) (t : ℝ) : Lower ι → ℝ :=
  fun p => if p.val = (a,b) then t else 0

omit [Fintype ι] in
theorem flat (s : ι → ℝ) : chart s 0 = 1 := by
  ext a b
  by_cases h : b < a
  · simp [chart, h, h.ne']
  · simp [chart, h, Matrix.one_apply]

omit [Fintype ι] in
theorem shear (s : ι → ℝ) {b a : ι} (hab : b < a) (t : ℝ) :
    chart s (axis b a t) = 1 + Matrix.single a b (s a / s b * t) := by
  ext u v
  by_cases h : v < u
  · by_cases hu : a = u
    · subst u
      by_cases hv : b = v
      · subst v
        simp [chart, axis, h, h.ne']
      · simp [chart, axis, h, h.ne', hv, Ne.symm hv]
    · simp [chart, axis, h, h.ne', hu, Ne.symm hu]
  · have hc : ¬(a = u ∧ b = v) := fun e => h (e.1 ▸ e.2 ▸ hab)
    simp [chart, h, Matrix.one_apply, hc]

omit [Fintype κ] in
theorem add_column (P : Matrix κ ι ℝ) (J : κ → ι) (hi : Function.Injective J)
    (j : κ) (a : ι) (t : ℝ) :
    cols (P * (1 + Matrix.single a (J j) t)) J =
      (cols P J).updateCol j ((fun i => P i (J j)) + t • (fun i => P i a)) := by
  rw [Matrix.mul_add, Matrix.mul_one]
  ext i k
  by_cases h : k = j
  · subst k
    rw [Matrix.updateCol_self]
    simp [cols, Matrix.mul_single_apply_same, mul_comm]
  · have h' : J k ≠ J j := fun e => h (hi e)
    rw [Matrix.updateCol_ne h]
    simp [cols, Matrix.mul_single_apply_of_ne _ _ _ _ _ h']

omit [Fintype ι] [LinearOrder ι] [Fintype κ] in
theorem replace_column (P : Matrix κ ι ℝ) (J : κ → ι) (j : κ) (a : ι) :
    (cols P J).updateCol j (fun i => P i a) = cols P (Function.update J j a) := by
  ext i k
  by_cases h : k = j <;> simp [cols, Function.update, h]

theorem single_root (P : Matrix κ ι ℝ) (s : ι → ℝ) (J : κ → ι)
    (hi : Function.Injective J) (j : κ) {a : ι} (ha : J j < a) (t : ℝ) :
    read P s J (axis (J j) a t) - read P s J 0 =
      s a / s (J j) * t * (cols P (Function.update J j a)).det := by
  unfold read
  rw [flat, Matrix.mul_one, shear s ha, add_column P J hi,
    Matrix.det_updateCol_add, Matrix.det_updateCol_smul, replace_column P J j a]
  have hu : (cols P J).updateCol j (fun i => P i (J j)) = cols P J :=
    (cols P J).updateCol_eq_self j
  rw [hu, add_sub_cancel_left]

end FlagRecovery.Smooth
