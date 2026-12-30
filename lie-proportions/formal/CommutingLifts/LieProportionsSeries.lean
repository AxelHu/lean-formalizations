module
public import CommutingLifts.LieProportionsPowers
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The three factors of the formal tensor series
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Series

open Radius PowerSeries

abbrev PS := PowerSeries ℝ

def shifted (u : ℕ → ℝ) : PS := mk u * X

@[simp] theorem shifted_const (u : ℕ → ℝ) : constantCoeff (shifted u) = 0 := by
  simp [shifted]

@[simp] theorem shifted_succ (u : ℕ → ℝ) (j : ℕ) :
    coeff (j+1) (shifted u) = u j := by
  simp [shifted, coeff_succ_mul_X]

theorem shifted_mul (u v : ℕ → ℝ) (k : ℕ) :
    coeff (k+1) (shifted u * shifted v) = ∑ j ∈ range k, u j * v (k-1-j) := by
  unfold shifted
  rw [← mul_assoc, coeff_succ_mul_X, mul_right_comm]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [coeff_succ_mul_X, coeff_mul]
    simp only [coeff_mk, Nat.add_sub_cancel]
    simpa [mul_comm] using Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => u i * v j) k

theorem factors (m p : ℕ) :
    (1 - shifted (rejected m p)) * (1 - shifted (letter m p)) =
      1 - shifted (block m) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [sub_mul, one_mul, mul_sub, mul_one]
    simp only [map_sub, shifted_succ, shifted_mul, renewal m p k]
    have h : allowed m p k + rejected m p k = block m k := by
      by_cases h : p ∣ k+1 <;> simp [allowed, rejected, h]
    linarith

def symSeries (m : ℕ) : PS := rescale (point m) (mk (sym m))

theorem sym_inverse (m : ℕ) : symSeries m * (1 - C (point m) * X) ^ (m+2) = 1 := by
  have e : sym m = fun k => (((m+1+k).choose (m+1)) : ℝ) := by
    funext k
    unfold sym
    rw [Nat.choose_symm_add, Nat.add_comm k]
  unfold symSeries
  rw [e, ← rescale_X, ← map_one (rescale (point m)), ← map_sub, ← map_pow, ← map_mul]
  rw [mk_add_choose_mul_one_sub_pow_eq_one, map_one]

theorem sym_block (m : ℕ) :
    (1 - C R * X) * symSeries m = 1 - shifted (block m) := by
  have hr : size m * point m = R := mul_div_cancel₀ _ (by linarith [two_le m] : size m ≠ 0)
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_comm (C R * X), ← mul_assoc]
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, symSeries, rescale_mk, sym_zero]
  | succ k =>
    simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, symSeries, coeff_rescale,
      coeff_mk, coeff_one, Nat.succ_ne_zero, ↓reduceIte, shifted_succ, block]
    rw [← hr, pow_succ]
    ring

theorem product (m p : ℕ) :
    (1 - shifted (rejected m p)) * (1 - shifted (letter m p)) *
      (1 - C (point m) * X) ^ (m+2) = 1 - C R * X := by
  rw [factors, ← sym_block, mul_assoc, sym_inverse, mul_one]

end Series

end LieProportions

end
end CommutingLifts
