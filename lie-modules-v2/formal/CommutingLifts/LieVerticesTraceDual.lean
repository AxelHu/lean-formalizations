module
public import CommutingLifts.LieVerticesNegativeStep
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace adjoint turns a contraction below zero into an inverse on the remaining degrees
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module

namespace Cancellation

variable {X K : Type} [Fintype X] [Field K]

local notation "M" => Matrix X X K

open Matrix

variable [DecidableEq X]

def dual (T : End K M) : End K M where
  toFun y := Matrix.of fun i j => trace (T (unitAt K (j,i)) * y)
  map_add' x y := by
    ext i j
    simp only [Matrix.add_apply,Matrix.of_apply,mul_add,trace_add]
  map_smul' a x := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.of_apply,mul_smul_comm,trace_smul,RingHom.id_apply]

theorem detects {x y : M} (h : ∀ z, trace (z*x) = trace (z*y)) : x = y := by
  ext i j
  simpa only [trace_single_mul,one_smul] using h (Matrix.single j i 1)

theorem duality (T : End K M) (x y : M) :
    trace (x * dual T y) = trace (T x * y) := by
  rw [← expand x]
  change trace ((∑ a : X × X, x a.1 a.2 • unitAt K a) * dual T y) =
    trace (T (∑ a : X × X, x a.1 a.2 • unitAt K a) * y)
  rw [sum_mul,trace_sum,map_sum,sum_mul,trace_sum]
  apply sum_congr rfl
  intro a _
  rw [map_smul,smul_mul_assoc,smul_mul_assoc,trace_smul,trace_smul]
  change x a.1 a.2 • trace (Matrix.single a.1 a.2 1 * dual T y) = _
  rw [trace_single_mul,one_smul]
  rfl

omit [DecidableEq X] in
theorem diff_trace (d x y : M) {s : K} (hs : s*s = 1) :
    trace (diff d s x * y) = s * trace (x * diff d s y) := by
  rw [diff_eq,diff_eq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,trace_add,
    trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc s s,
    hs,one_mul,add_comm,← mul_assoc x d y,← mul_assoc x y d,trace_mul_cycle x y d]

omit [DecidableEq X] in
theorem low_pairing (w : X → ℤ) (x y : M) :
    trace (Low w (-1) x * y) + trace (x * Low w 0 y) = trace (x*y) := by
  simp only [trace,diag_apply,Matrix.mul_apply]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [low_entry,low_entry]
  split
  · next h => rw [ite_eq_right (by omega),mul_zero,add_zero]
  · next h => rw [ite_eq_left (by omega),zero_mul,zero_add]

theorem dual_inverse {w : X → ℤ} {d : M} (step : Step w d) {s : K} (hs : s*s = 1)
    {T : End K M} (hh : ∀ x : M, diff d s (T (diff d s x)) = Low w (-1) (diff d s x)) :
    ∀ x : M, diff d s ((T + s • dual T) (diff d s x)) = diff d s x := by
  intro x
  apply detects
  intro y
  have ha : trace (y * diff d s (dual T (diff d s x))) =
      trace (diff d s (T (diff d s y)) * x) := by
    rw [diff_trace d _ x hs]
    have he := diff_trace d y (dual T (diff d s x)) hs
    rw [duality] at he
    rw [he,← mul_assoc,hs,one_mul]
  have hb := low_pairing w (diff d s y) x
  rw [diff_trace d y _ hs,diff_trace d y _ hs] at hb
  have hc := congrArg (s * ·) hb
  rw [mul_add,← mul_assoc,hs,one_mul,← mul_assoc s s,hs,one_mul] at hc
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,mul_add,mul_smul_comm,
    trace_add,trace_smul,smul_eq_mul,ha,hh,hh,step.low_diff,
    show (-1 : ℤ)+1 = 0 by decide,add_comm]
  exact hc

end Cancellation

end LieVertices

end
end CommutingLifts
