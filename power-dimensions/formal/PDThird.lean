import PDReplica

/-! # The third power inequality for Borel probabilities -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Approach an arbitrary extended nonnegative endpoint from below, including infinity.
The zero case needs an explicit base estimate. -/
theorem approach {a b : ℝ≥0∞} {f : ℝ≥0∞ → ℝ≥0∞} (hf : Continuous f)
    (h : ∀ s : ℝ≥0, s = 0 ∨ (s : ℝ≥0∞) < a → f s ≤ b) :
    f a ≤ b := by
  by_cases ha : a = 0
  · simpa only [ha, ENNReal.coe_zero] using h 0 (.inl rfl)
  haveI : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr ha⟩
  apply le_of_tendsto ((hf.tendsto a).mono_left nhdsWithin_le_nhds :
    Tendsto f (𝓝[<] a) (𝓝 (f a)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨s, rfl, hs⟩ := ENNReal.lt_iff_exists_coe.mp hr
  exact h s (.inr hs)

variable [SecondCountableTopology X] [BorelSpace X]
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable [SecondCountableTopology Y] [BorelSpace Y]

theorem full_regular_or_zero (μ : Measure X) [IsProbabilityMeasure μ] {s : ℝ≥0}
    (h : s = 0 ∨ (s : ℝ≥0∞) < fullDim μ) : μ (regular μ s) ≠ 0 := by
  rcases h with rfl | h
  · simp [all_regular_zero]
  exact regular_positive h

theorem positive_regular_or_zero (μ : Measure X) [IsProbabilityMeasure μ] {s : ℝ≥0}
    (h : s = 0 ∨ (s : ℝ≥0∞) < positiveDim μ) : μ (regular μ s)ᶜ = 0 := by
  rcases h with rfl | h
  · simp [all_regular_zero]
  exact regular_full h

/-- Repeating the second factor. All metrics on products are max metrics.
No regularity, finiteness of dimension, or separate growth hypotheses are needed. -/
theorem repeat_second (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fullDim (μ.prod ν) + positiveDim (ν.prod ν) / 2 ≤
    fullDim (μ.prod (ν.prod ν)) := by
  refine approach (f := fun a => a + positiveDim (ν.prod ν) / 2)
    (continuous_id.add continuous_const) ?_
  intro s hs
  refine approach (f := fun b => (s : ℝ≥0∞) + b / 2)
    (continuous_const.add (ENNReal.continuous_div_const 2 (by norm_num))) ?_
  intro t ht
  have h := copy_event (measurable_regular _ _) (full_regular_or_zero _ hs)
    (positive_regular_or_zero _ ht) (fun _ _ _ ha hb hc => three_balls ha hb hc)
  simpa only [ENNReal.coe_add, ENNReal.coe_div (show (2 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_two] using le_full_of_regular h

/-- The exact Hausdorff statement using the infima over full and positive Borel sets. -/
theorem third_power (μ : Measure X) [IsProbabilityMeasure μ] :
    fullDim (μ.prod μ) + positiveDim (μ.prod μ) / 2 ≤ fullDim (μ.prod (μ.prod μ)) :=
  repeat_second μ μ

end ProductRates
