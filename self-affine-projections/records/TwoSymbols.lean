import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Records
open Filter
open scoped Topology

/-! The strict separation of the dimension and energy tests in the two-symbol
example. The only estimates on the exponents here are the displayed bounds
on c₁, the inequality c₁ ≤ c₂, and the cylinder upper bound for directions. -/
namespace Example

def entropy : ℝ := Real.log 4 - 3 / 4 * Real.log 3
def cMin : ℝ := Real.log (12 / 7) - 1 / 4 * Real.log (4 / 3)
def cMax : ℝ := Real.log (12 / 7)

theorem log_comparisons :
    cMax < entropy ∧ entropy < 4 / 3 * cMin ∧
    entropy < 2 / 3 * Real.log 3 := by
  have e₁ := Real.log_lt_log (x := (3 : ℝ) ^ 7) (y := 7 ^ 4)
    (by norm_num) (by norm_num)
  have e₂ := Real.log_lt_log (x := (7 : ℝ) ^ 16) (y := 3 ^ 29)
    (by norm_num) (by norm_num)
  have e₃ := Real.log_lt_log (x := (4 : ℝ) ^ 12) (y := 3 ^ 17)
    (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at e₁ e₂ e₃
  have e₄ : Real.log (12 / 7) = Real.log 4 + Real.log 3 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (12 : ℝ) = 4 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have e₅ : Real.log (4 / 3) = Real.log 4 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at e₁ e₂ e₃
  unfold cMax cMin entropy
  constructor
  · linarith
  constructor <;> linarith

theorem dimension_gap {c₁ c₂ u : ℝ} (lower : cMin ≤ c₁)
    (upper : c₁ ≤ cMax) (ordered : c₁ ≤ c₂)
    (direction : u ≤ entropy / Real.log 3) :
    1 < 1 + (entropy - c₁) / c₂ ∧
    1 + (entropy - c₁) / c₂ < 4 / 3 ∧ u < 2 / 3 ∧
    1 + (entropy - c₁) / c₂ + u < 2 := by
  obtain ⟨ha, hb, hc⟩ := log_comparisons
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmax : 0 < cMax := Real.log_pos (by norm_num)
  have hpos : 0 < c₂ := by linarith
  have h₁ := div_pos (sub_pos.mpr (upper.trans_lt ha)) hpos
  have h₂ : (entropy - c₁) / c₂ < 1 / 3 := by
    rw [div_lt_iff₀ hpos]
    linarith
  have h₃ : u < 2 / 3 := direction.trans_lt ((div_lt_iff₀ hlog).mpr hc)
  refine ⟨?_, ?_, h₃, ?_⟩ <;> linarith

theorem energy_ratio :
    ((3 / 4 : ℝ) ^ 2 / (7 / 12) + (1 / 4 : ℝ) ^ 2 / (2 * (7 / 12))) =
      57 / 56 ∧ (1 : ℝ) < 57 / 56 := by norm_num

end Example

end FlagRecovery.Records
