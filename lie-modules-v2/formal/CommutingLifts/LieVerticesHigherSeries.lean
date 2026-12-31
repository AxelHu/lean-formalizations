module

public import CommutingLifts.LieVerticesHigherAdvance
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring

/-!
# Ordinary series and summation of all earlier degrees
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries Profile

abbrev PS := PowerSeries ℚ

def gen (f : ℕ → ℕ) : PS := PowerSeries.mk (fun n => (f n : ℚ))
def positive (f : ℕ → ℕ) : PS := X * gen f

theorem read (f : ℕ → ℕ) (n : ℕ) : coeff n (gen f) = f n := coeff_mk _ _

theorem read_positive (f : ℕ → ℕ) (n : ℕ) :
    coeff (n+1) (positive f) = f n := by rw [positive,coeff_succ_X_mul,read]

theorem gen_empty : gen (fun _ => 0) = 0 := by
  apply PowerSeries.ext
  intro n
  rw [read,map_zero,Nat.cast_zero]

def geometric : PS := (1 - X)⁻¹

theorem geometric_mul : (1 - X) * geometric = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem geometric_add : 1 + X * geometric = geometric := by
  have h := geometric_mul
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at h
  exact h.symm

theorem geometric_coeff (n : ℕ) : coeff n geometric = 1 := by
  induction n with
  | zero => rw [← geometric_add,map_add,coeff_zero_X_mul,add_zero,coeff_one,ite_eq_left rfl]
  | succ n ih =>
    rw [← geometric_add,map_add,coeff_succ_X_mul,ih,coeff_one,ite_eq_right (Nat.succ_ne_zero _),
      zero_add]

def prev (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i

theorem prev_sub (f : ℕ → ℕ) : (1 - X) * gen (prev f) = X * gen f := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub]
  cases n with
  | zero => rw [coeff_zero_X_mul,coeff_zero_X_mul,read]; simp [prev]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,read,read,read,prev,prev,sum_range_succ,
      Nat.cast_add,add_sub_cancel_left]

theorem prev_eq (f : ℕ → ℕ) : gen (prev f) = (X * geometric) * gen f := by
  calc
    _ = geometric * ((1 - X) * gen (prev f)) := by
      rw [← mul_assoc,mul_comm geometric,geometric_mul,one_mul]
    _ = _ := by rw [prev_sub,← mul_assoc,mul_comm geometric]

def factor (b : ℕ) : PS := (b : PS) + X * geometric

def P (p a : ℕ) : PS := ∏ j ∈ range a, factor (p^j)

theorem P_step (p a : ℕ) : P p (a+1) = factor (p^a) * P p a := by
  rw [P,P,prod_range_succ,mul_comm]

theorem P_zero (p : ℕ) : P p 0 = 1 := by simp [P]

theorem P_one (p : ℕ) : P p 1 = geometric := by
  rw [P_step,P_zero,mul_one,pow_zero,factor,Nat.cast_one,geometric_add]

end Series

end
end CommutingLifts.LieVertices.Higher
