module
public import CommutingLifts.LieVerticesLiftLayer
public import Mathlib.Tactic.NoncommRing

/-!
# Two opposite corrections of an approximate contraction in a noncommutative ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace HomotopyLift

variable {A : Type} [Ring A] {d h e z : A}

def miss (d h : A) := 1 - (d*h + h*d)

def unitTest (d h e : A) := d*h + h*d + e


theorem miss_commutes (sq : d*d = 0) (h : A) : d * miss d h = miss d h * d := by
  rw [miss,mul_sub,sub_mul,mul_one,one_mul,mul_add,add_mul,← mul_assoc d d,
    mul_assoc h d d,sq,zero_mul,mul_zero,zero_add,add_zero,mul_assoc d h d]

theorem miss_product (sq : d*d = 0) (h k : A) :
    miss d h * miss d k = miss d (h + miss d h * k) := by
  calc
    _ = miss d h - (miss d h * (d*k) + miss d h * (k*d)) := by
      rw [show miss d k = 1 - (d*k+k*d) from rfl,mul_sub,mul_one,mul_add]
    _ = miss d h - (d*(miss d h*k) + miss d h*k*d) := by
      rw [← mul_assoc (miss d h) d,← miss_commutes sq,mul_assoc d,
        mul_assoc (miss d h) k]
    _ = _ := by unfold miss; noncomm_ring

theorem test_difference (sq : d*d = 0) (h e : A) :
    unitTest d h e * d - d * unitTest d h e = e*d - d*e := by
  rw [unitTest,add_mul,add_mul,mul_add,mul_add,mul_assoc h d d,← mul_assoc d d h,
    sq,mul_zero,zero_mul,add_zero,zero_add,mul_assoc d h d,add_sub_add_left_eq_sub]

variable (sq : d*d = 0) (hz : unitTest d h e * z = 1) (hz' : z * unitTest d h e = 1)

include sq hz hz'

theorem switch : d*z - z*d = z*(e*d-d*e)*z := by
  rw [← test_difference sq h e,mul_sub,← mul_assoc z (unitTest d h e),hz',one_mul,
    sub_mul,mul_assoc z, mul_assoc d,hz,mul_one]

theorem right_error :
    miss d (h*z) = e*z + h*z*e*d*z - h*z*d*e*z := by
  calc
    _ = unitTest d h e * z - (d*(h*z) + h*z*d) := by rw [hz,miss]
    _ = e*z + h*(d*z-z*d) := by unfold unitTest; noncomm_ring
    _ = _ := by rw [switch sq hz hz']; noncomm_ring

theorem left_error :
    miss d (z*h) = z*e - z*e*d*z*h + z*d*e*z*h := by
  calc
    _ = z * unitTest d h e - (d*(z*h) + z*h*d) := by rw [hz',miss]
    _ = z*e - (d*z-z*d)*h := by unfold unitTest; noncomm_ring
    _ = _ := by rw [switch sq hz hz']; noncomm_ring

end HomotopyLift

end LieVertices

end
end CommutingLifts
