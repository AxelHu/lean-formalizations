import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Logarithm enclosures by the odd terms in the power series. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real

theorem log_sandwich {y x lo hi : ℝ} (n : ℕ) (eq : (1+x)/(1-x) = y)
    (p : 0 ≤ x) (u : x < 1)
    (lower : lo ≤ 2*∑ i ∈ Finset.range n, x^(2*i+1)/(2*i+1))
    (upper : 2*((∑ i ∈ Finset.range n, x^(2*i+1)/(2*i+1)) +
        x^(2*n+1)/(1-x^2)) ≤ hi) : lo ≤ log y ∧ log y ≤ hi := by
  have a := sum_range_le_log_div p u n
  have b := log_div_le_sum_range_add p u n
  rw [eq] at a b
  constructor <;> linarith only [a,b,lower,upper]

set_option maxHeartbeats 800000 in
theorem log_unit :
    287682072451/10^12 ≤ log (4/3) ∧ log (4/3) ≤ 287682072453/10^12 := by
  apply log_sandwich (x := 1/7) 7 <;> norm_num [Finset.sum_range_succ]

end Critical.Cantor.Walk
