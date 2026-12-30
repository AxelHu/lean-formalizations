import AllPrefixes
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Probabilities on the same sampled cell evaluated with two different
prefixes. The measurable score, rather than either conditional
probability alone, has a simultaneous almost sure bound.
-/

noncomputable section
namespace FlagRecovery.Charge
open MeasureTheory Filter Real
open scoped ENNReal

/-- Raw masses of the event with the additional reading and of its
conditioning cell. We only use positive sampled cells. -/
structure Cells where
  atom : ℝ≥0∞
  parent : ℝ≥0∞
  positive : 0 < atom
  inside : atom ≤ parent
  finite : parent ≠ ⊤

namespace Cells

def price (p : Cells) : ℝ := log p.parent.toReal - log p.atom.toReal
def ratio (p q : Cells) : ℝ≥0∞ := p.atom / q.atom * (q.parent / p.parent)

variable (p q : Cells)

theorem atomic : p.atom ≠ ⊤ := ne_of_lt (lt_of_le_of_lt p.inside p.finite.lt_top)

theorem base : 0 < p.parent := p.positive.trans_le p.inside

theorem nonnegative : 0 ≤ p.price := by
  unfold price
  have g := ENNReal.toReal_pos p.positive.ne' p.atomic
  exact sub_nonneg.mpr (log_le_log g (ENNReal.toReal_mono p.finite p.inside))

theorem log_ratio :
    log (p.ratio q).toReal = q.price - p.price := by
  have a := ENNReal.toReal_pos p.positive.ne' p.atomic
  have b := ENNReal.toReal_pos q.positive.ne' q.atomic
  have c := ENNReal.toReal_pos p.base.ne' p.finite
  have d := ENNReal.toReal_pos q.base.ne' q.finite
  unfold ratio price
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
    log_mul (by positivity) (by positivity), log_div a.ne' b.ne', log_div d.ne' c.ne']
  ring

theorem compare {v : ℝ≥0∞} (f : v ≠ ⊤) (h : p.ratio q ≤ v) :
    q.price ≤ p.price + log v.toReal := by
  have a := ENNReal.toReal_pos p.positive.ne' p.atomic
  have b := ENNReal.toReal_pos q.positive.ne' q.atomic
  have c := ENNReal.toReal_pos p.base.ne' p.finite
  have d := ENNReal.toReal_pos q.base.ne' q.finite
  have t : 0 < (p.ratio q).toReal := by
    unfold ratio
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
    positivity
  linarith only [log_le_log t (ENNReal.toReal_mono f h),p.log_ratio q]

end Cells

def logFee (n k : ℕ) : ℝ := log (allowance n k).toReal

theorem fee_nonneg (n k : ℕ) : 0 ≤ logFee n k := by
  unfold logFee allowance
  rw [ENNReal.toReal_ofReal (by positivity)]
  apply log_nonneg
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_cast; omega)
  · simp

variable {Ω B I J : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure Ω} {T : ℕ → Type*} [∀ n, Fintype (T n)]

theorem simultaneous (r : ∀ n, T n → Trial μ B I J) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i : T n, ∀ p q : Cells,
      p.ratio q = (r n i).value x →
      q.price ≤ p.price + logFee n (Fintype.card (T n)) := by
  filter_upwards [all_intervals r] with x hx
  filter_upwards [hx] with n hn
  intro i p q e
  exact p.compare q ENNReal.ofReal_ne_top (e.le.trans (hn i).le)

end FlagRecovery.Charge
