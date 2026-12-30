import LocalTest

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

/-- A choice independent of the marked cells and of the terminal depth. -/
structure Choice (δ C β a : ℝ) (M : ℕ) : Prop where
  positive : 0 < a
  slow : a ≤ β/2
  start : 0 < M
  base : exp (M*a) * (1-δ) ≤ 1 - δ/2
  tail : C * exp (β/2) * exp (-(β/2))^M ≤ δ/8 * (1-exp (-(β/2)))

theorem choose_constants {δ C β : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hc : 0 < C) (hb : 0 < β) :
    ∃ a M, Choice δ C β a M := by
  let r := exp (-(β/2))
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hn : 0 < r := exp_pos _
  have ht : 0 < δ/8 * (1-r) / (C * exp (β/2)) :=
    div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ht hr
  let M := k+1
  have hm : (0:ℝ) < M := by dsimp [M]; positivity
  have hy : 0 < 1-δ := by linarith
  have hx : 1 < (1-δ/2)/(1-δ) := (lt_div_iff₀ hy).mpr (by linarith)
  let a := min (β/2) (log ((1-δ/2)/(1-δ)) / M)
  refine ⟨a,M, ⟨lt_min (by positivity) (div_pos (log_pos hx) hm), min_le_left _ _,
    Nat.zero_lt_succ _, ?_, ?_⟩⟩
  · apply (le_div_iff₀ hy).mp
    apply (le_log_iff_exp_le (zero_lt_one.trans hx)).mp
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  · have hs : r^M ≤ r^k := by
      rw [show M = k+1 by rfl, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hr.le
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C * exp (β/2))).mp (hs.trans hk.le)

theorem geom {r : ℝ} (hr : 0 < r) {M J : ℕ} (hm : M ≤ J) :
    (1-r) * (∑ m ∈ Ico M J, r^m) ≤ r^M := by
  have h := sum_Ico_sub (fun i => r^i) hm
  have he (m : ℕ) (_ : m ∈ Ico M J) : (1-r) * r^m = -(r^(m+1)-r^m) := by
    rw [pow_succ]
    ring
  rw [mul_sum, sum_congr rfl he, sum_neg_distrib, h]
  linarith [pow_pos hr J]

theorem envelope {a β : ℝ} (h : a ≤ β/2) (m : ℕ) :
    exp (((m+1:ℕ):ℝ)*a) * exp (-(m*β)) ≤ exp (β/2) * exp (-(β/2))^m := by
  rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_succ]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]

end Cells
end FlagRecovery.Density
