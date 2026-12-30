import UpdateCost

/-! Cancellation at arbitrarily large scales.
Two non-negative observations can have the same law and infinite
expectation. If their difference is integrable, its expectation is
nevertheless zero. We use this on the sampled coarse surprisals. -/

noncomputable section
namespace FlagRecovery.Balance
open MeasureTheory Real Set Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ}

def trim (n : ℕ) (x : ℝ) : ℝ := min x (n:ℝ)

theorem finite (mu : Measurable U) (pos : ∀ᵐ x ∂P, 0 ≤ U x) (n : ℕ) :
    Integrable (fun x => trim n (U x)) P := by
  apply (integrable_const (μ := P) (n:ℝ)).mono'
  · unfold trim
    exact (mu.min measurable_const).aestronglyMeasurable
  filter_upwards [pos] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ trim n (U x) from
    le_min hx (Nat.cast_nonneg n))]
  exact min_le_right _ _

theorem trimmed_zero (mu : Measurable U) (mv : Measurable V)
    (up : ∀ᵐ x ∂P, 0 ≤ U x) (vp : ∀ᵐ x ∂P, 0 ≤ V x)
    (distrib : P.map U = P.map V) (n : ℕ) :
    (∫ x, trim n (U x) - trim n (V x) ∂P) = 0 := by
  have m : Measurable (trim n) := measurable_id.min measurable_const
  rw [integral_sub (finite mu up n) (finite mv vp n),
    ← integral_map mu.aemeasurable m.aestronglyMeasurable,
    ← integral_map mv.aemeasurable m.aestronglyMeasurable, distrib, sub_self]

end FlagRecovery.Balance
