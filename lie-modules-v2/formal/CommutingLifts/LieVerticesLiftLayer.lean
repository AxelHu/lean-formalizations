module
public import CommutingLifts.LieVerticesBoxSign
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weight calculus for lifting a homotopy through a local homomorphism
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R


def Degree (w : X → ℤ) (j : ℤ) (x : M) := ∀ i l, w i ≠ w l + j → x i l = 0

def Rows (w : X → ℤ) (j : ℤ) (x : M) := ∀ i l, w i ≠ j → x i l = 0

variable {x y z : Matrix X X R}

theorem Degree.add (hx : Degree w j x) (hy : Degree w j y) : Degree w j (x+y) := by
  intro i l h
  rw [Matrix.add_apply,hx i l h,hy i l h,zero_add]

theorem Degree.sub (hx : Degree w j x) (hy : Degree w j y) : Degree w j (x-y) := by
  intro i l h
  rw [Matrix.sub_apply,hx i l h,hy i l h,sub_zero]

theorem Degree.one [DecidableEq X] : Degree w 0 (1 : M) := by
  intro i l h
  have hn : i ≠ l := by intro he; apply h; rw [he,add_zero]
  rw [Matrix.one_apply,ite_eq_right hn]

variable [Fintype X]

theorem Degree.mul (hx : Degree w j x) (hy : Degree w k y) : Degree w (j+k) (x*y) := by
  intro i l h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro b _
  by_cases e : w i = w b + j
  · rw [hy b l (by omega),mul_zero]
  · rw [hx i b e,zero_mul]

theorem Rows.mul (hx : Rows w j x) (y : M) : Rows w j (x*y) := by
  intro i l h
  rw [Matrix.mul_apply]
  exact sum_eq_zero (fun b _ => by rw [hx i b h,zero_mul])

theorem Degree.left (hx : Degree w j x) (hy : Rows w k y) : Rows w (k+j) (x*y) := by
  intro i l h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro b _
  by_cases e : w b = k
  · rw [hx i b (by omega),zero_mul]
  · rw [hy b l e,mul_zero]

variable [DecidableEq X]

theorem Degree.inverse (hx : Degree w 0 x) (hz : x*z = 1) (hz' : z*x = 1) : Degree w 0 z := by
  intro i l h
  let a := diagonal (fun b => if w b = w i then (1 : R) else 0)
  have hc : x*a = a*x := by
    ext b c
    unfold a
    rw [mul_diagonal,diagonal_mul]
    by_cases e : w b = w c
    · rw [e,mul_comm]
    · rw [hx b c (by omega),mul_zero,zero_mul]
  have he : a*z = z*a := by
    calc
      a*z = z*(x*a)*z := by rw [← Matrix.mul_assoc z,hz',one_mul]
      _ = z*a := by rw [hc,Matrix.mul_assoc z,Matrix.mul_assoc a,hz,mul_one]
  have hh := congrArg (fun m => m i l) he
  change (a*z) i l = (z*a) i l at hh
  have hn : w l ≠ w i := by omega
  simpa only [a,diagonal_mul,mul_diagonal,ite_true,ite_eq_right hn,one_mul,mul_zero] using hh

end HomotopyLift

end LieVertices

end
end CommutingLifts
