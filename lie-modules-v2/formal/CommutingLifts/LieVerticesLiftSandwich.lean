module
public import CommutingLifts.LieVerticesLiftDefect

/-!
# The product of the two errors is concentrated in the desired degree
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

variable [Fintype X] [DecidableEq X] {d h e z : Matrix X X R}

variable (sd : Degree w (-1) d) (sh : Degree w 1 h) (se : Degree w 0 e)
    (he : Rows w n e) (sq : d*d = 0)
    (hz : unitTest d h e * z = 1) (hz' : z * unitTest d h e = 1)

include sd sh se in
theorem zero_weight : Degree w 0 (unitTest d h e) := by
  have a : Degree w 0 (d*h) := by simpa using sd.mul sh
  have b : Degree w 0 (h*d) := by simpa using sh.mul sd
  exact (a.add b).add se

include sd sh se hz hz'
theorem inverse_weight : Degree w 0 z := (zero_weight sd sh se).inverse hz hz'

theorem right_weight : Degree w 0 (miss d (h*z)) := by
  have k : Degree w 1 (h*z) := by simpa using sh.mul (inverse_weight sd sh se hz hz')
  have a : Degree w 0 (d*(h*z)) := by simpa using sd.mul k
  have b : Degree w 0 (h*z*d) := by simpa using k.mul sd
  exact Degree.one.sub (a.add b)

theorem left_weight : Degree w 0 (miss d (z*h)) := by
  have k : Degree w 1 (z*h) := by simpa using (inverse_weight sd sh se hz hz').mul sh
  have a : Degree w 0 (d*(z*h)) := by simpa using sd.mul k
  have b : Degree w 0 (z*h*d) := by simpa using k.mul sd
  exact Degree.one.sub (a.add b)

include he sq

theorem right_below (i l : X) (hi : w i < n) : miss d (h*z) i l = 0 := by
  have a := sh.mul (inverse_weight sd sh se hz hz')
  have s := ((a.left he).mul d).mul z
  have t := ((a.mul sd).left he).mul z
  rw [right_error sq hz hz',Matrix.sub_apply,Matrix.add_apply,(he.mul z) i l (by omega),
    s i l (by omega),t i l (by omega),zero_add,sub_zero]

theorem left_above (i l : X) (hi : n < w i) : miss d (z*h) i l = 0 := by
  have a := inverse_weight sd sh se hz hz'
  have s := (((a.left he).mul d).mul z).mul h
  have t := (((a.mul sd).left he).mul z).mul h
  rw [left_error sq hz hz',Matrix.add_apply,Matrix.sub_apply,a.left he i l (by omega),
    s i l (by omega),t i l (by omega),sub_zero,zero_add]

theorem isolate (i l : X) (hn : (miss d (h*z) * miss d (z*h)) i l ≠ 0) :
    w i = n ∧ w l = n := by
  have a := right_weight sd sh se hz hz'
  have b := left_weight sd sh se hz hz'
  rw [Matrix.mul_apply] at hn
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hr₁ := left_ne_zero_of_mul hr
  have hr₂ := right_ne_zero_of_mul hr
  have hw := not_ne_iff.mp (mt (a i r) hr₁)
  have hw' := not_ne_iff.mp (mt (b r l) hr₂)
  have i' := mt (right_below sd sh se he sq hz hz' i r) hr₁
  have r' := mt (left_above sd sh se he sq hz hz' r l) hr₂
  omega

end HomotopyLift

end LieVertices

end
end CommutingLifts
