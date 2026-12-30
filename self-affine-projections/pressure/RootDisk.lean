import ScalarRoot
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Series


variable {R : Type*} [NormedField R] {a : ℕ → R} {p s J : ℝ}

/-- The free radius J is an upper bound for the reciprocal root. -/
structure Disk (p s J : ℝ) : Prop where
  size : 0 ≤ p
  growth : 0 ≤ s
  base : 1 ≤ J
  gap : J*s < 1
  stable : 1 + J*p*(1-J*s)⁻¹ ≤ J
  contraction : p*((1-J*s)⁻¹)^2 ≤ 1/2

def centered (a : ℕ → R) (k : ℕ) := a k - if k = 0 then 1 else 0

def Cluster (a : ℕ → R) (p s : ℝ) := ∀ k, ‖centered a k‖ ≤ p*s^k

def perturbation (a : ℕ → R) (z : R) (k : ℕ) := z^(k+1) * centered a k

def iterateRoot (a : ℕ → R) (z : R) : R := 1 - ∑' k, perturbation a z k

theorem disk_power {z y : R} (hJ : 0 ≤ J) (hz : ‖z‖ ≤ J) (hy : ‖y‖ ≤ J) (k : ℕ) :
    ‖z^(k+1)-y^(k+1)‖ ≤ ((k:ℝ)+1)*J^k*‖z-y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show z^(k+1+1)-y^(k+1+1) =
      z * (z^(k+1)-y^(k+1)) + (z-y) * y^(k+1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Nat.cast_succ]
    refine (add_le_add (mul_le_mul hz ih (norm_nonneg _) hJ)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _))).trans_eq ?_
    ring

theorem geometric_derivative (h : Disk p s J) :
    HasSum (fun k : ℕ => ((k:ℝ)+1)*(J*s)^k) (((1-J*s)⁻¹)^2) := by
  have hr := mul_nonneg (zero_le_one.trans h.base) h.growth
  have hs : ‖J*s‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg hr]; exact h.gap
  simpa [Ring.inverse_eq_inv] using
    hasSum_choose_mul_geometric_of_norm_lt_one' 1 hs

variable (h : Disk p s J) (ha : Cluster a p s)
include h ha

theorem small_term {z : R} (hz : ‖z‖ ≤ J) (k : ℕ) :
    ‖perturbation a z k‖ ≤ J*p*(J*s)^k := by
  rw [perturbation, norm_mul, norm_pow]
  have hj := zero_le_one.trans h.base
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (ha k)
    (norm_nonneg _) (pow_nonneg hj _)).trans_eq ?_
  rw [mul_pow]
  ring

theorem diff_term {z y : R} (hz : ‖z‖ ≤ J) (hy : ‖y‖ ≤ J) (k : ℕ) :
    ‖perturbation a z k - perturbation a y k‖ ≤
      p * (((k:ℝ)+1) * (J*s)^k) * ‖z-y‖ := by
  have hj := zero_le_one.trans h.base
  rw [perturbation, perturbation, ← sub_mul, norm_mul]
  refine (mul_le_mul (disk_power hj hz hy k) (ha k) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

end Series

end FlagRecovery.Pressure
