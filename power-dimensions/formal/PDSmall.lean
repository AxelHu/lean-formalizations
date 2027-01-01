import PDVitali

/-! # The complement of the pointwise growth set -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable [SecondCountableTopology X] [BorelSpace X]

theorem hausdorff_bad (μ : Measure X) (s : ℝ≥0) :
    μH[(s : ℝ)] (regular μ s)ᶜ ≤ (ENNReal.ofReal 8) ^ (s : ℝ) * μ univ := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hcov (n : ℕ) := heavy_family μ s (hp n)
  let u := fun n : ℕ => (hcov n).choose
  letI : ∀ n : ℕ, Countable (u n) := fun n => (hcov n).choose_spec.1.to_subtype
  have ht : Tendsto (fun n => ENNReal.ofReal (8 * r n)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (hr.const_mul 8)
  apply (Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => (u n))
    (s : ℝ) (regular μ s)ᶜ _ ht (fun _ i => larger i.val)
    (.of_forall fun n => (hcov n).choose_spec.2.2.1)
    (.of_forall fun n => (hcov n).choose_spec.2.1)).trans
  exact liminf_le_of_frequently_le
    (Eventually.frequently (.of_forall fun n => (hcov n).choose_spec.2.2.2))

theorem dim_bad (μ : Measure X) [IsFiniteMeasure μ] (s : ℝ≥0) :
    dimH (regular μ s)ᶜ ≤ s := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg
      ENNReal.ofReal_ne_top).ne (measure_ne_top μ _)) (hausdorff_bad μ s)

end ProductRates
