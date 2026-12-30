import Ellipsoid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Ball

open Real

/-- A fixed linear loss absorbs a square-root oscillation. -/
theorem absorb {c d R : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    √(4*c*d*R) ≤ c*d + R := by
  have hx : 0 ≤ 4*c*d*R := by positivity
  have hy : 0 ≤ c*d + R := by positivity
  nlinarith [sq_nonneg (c*d-R), sq_sqrt hx]

def total (n : ℕ) (f : ℕ → ℝ) := ∑ k ∈ range (n+1), exp (f k)

theorem total_pos (n : ℕ) (f : ℕ → ℝ) : 0 < total n f :=
  sum_pos (fun _ _ => exp_pos _) nonempty_range_add_one

theorem log_total_le {n : ℕ} {f : ℕ → ℝ} {U : ℝ}
    (h : ∀ k ≤ n, f k ≤ U) :
    log (total n f) ≤ U + log (n+1 : ℝ) := by
  have he := sum_le_card_nsmul (range (n+1)) (fun k => exp (f k)) (exp U)
    (fun k hk => exp_le_exp.mpr (h k (Nat.le_of_lt_succ (mem_range.mp hk))))
  rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at he
  have hlog := log_le_log (total_pos n f) he
  rw [log_mul (by positivity) (exp_pos U).ne', log_exp, add_comm] at hlog
  exact hlog

theorem log_total_ge {n k : ℕ} {f : ℕ → ℝ} (hk : k ≤ n) :
    f k ≤ log (total n f) := by
  have h : exp (f k) ≤ total n f :=
    single_le_sum (f := fun i => exp (f i)) (fun i _ => (exp_pos _).le)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  simpa only [log_exp] using log_le_log (exp_pos _) h

/-- The penalty is charged to a competing index. Both the integer
window and the fractional one-point approximation use this estimate. -/
def Pays (s f : ℕ → ℝ) (c R : ℝ) (k j : ℕ) : Prop :=
  f k ≤ s k - c * |(k:ℝ) - j| + R ∧
  s k ≤ s j + √(4 * c * |(k:ℝ) - j| * R) + R

theorem pays_le {s f : ℕ → ℝ} {c R : ℝ} {k j : ℕ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (h : Pays s f c R k j) :
    f k ≤ s j + 3*R := by
  linarith [h.1, h.2, absorb hc (abs_nonneg ((k:ℝ) - j)) hR]

/-- Sandwich the logarithm of the sum, keeping the exact lower constant. -/
theorem envelope {s f : ℕ → ℝ} {n : ℕ} {J : Finset ℕ} (hn : J.Nonempty)
    {c R t : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (cover : ∀ k ≤ n, ∃ j ∈ J, Pays s f c R k j)
    (lower : ∀ j ∈ J, j ≤ n ∧ s j - t ≤ f j) :
    J.sup' hn s - t ≤ log (total n f) ∧
    log (total n f) ≤ J.sup' hn s + 3*R + log (n+1 : ℝ) := by
  constructor
  · obtain ⟨j, hj, hu⟩ := exists_mem_eq_sup' hn s
    rw [hu]
    exact (lower j hj).2.trans (log_total_ge (lower j hj).1)
  · apply log_total_le
    intro k hk
    obtain ⟨j, hj, hp⟩ := cover k hk
    exact (pays_le hc hR hp).trans (add_le_add_left (le_sup' s hj) _)

end Ball
end FlagRecovery.Records
