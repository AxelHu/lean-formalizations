import PDSmall

/-! # Hausdorff dimensions at positive mass and at full mass -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Infimum over all Borel sets of positive mass. -/
def positiveDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ A : Set X, ⨅ (_ : MeasurableSet A), ⨅ (_ : μ A ≠ 0), dimH A

/-- Infimum over all Borel sets of full mass. -/
def fullDim (μ : Measure X) : ℝ≥0∞ :=
  ⨅ A : Set X, ⨅ (_ : MeasurableSet A), ⨅ (_ : μ Aᶜ = 0), dimH A

variable [BorelSpace X]

/-- The upper distribution estimate follows directly from the covering definition
of Hausdorff measure, even for subsets with no measurability assumption. -/
theorem dim_positive_inter {μ : Measure X} {s : ℝ≥0} {E : Set X}
    (h : μ (E ∩ regular μ s) ≠ 0) : (s : ℝ≥0∞) ≤ dimH E := by
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hz
  apply h
  rw [regular_iUnion, Set.inter_iUnion]
  apply measure_iUnion_null
  intro n
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have dh := Measure.absolutelyContinuous_of_le (dominated_light μ s hp) hz
  rw [Measure.restrict_apply' (closed_light _ _ _).measurableSet] at dh
  exact dh

theorem le_full_of_regular {μ : Measure X} {s : ℝ≥0} (h : μ (regular μ s) ≠ 0) :
    (s : ℝ≥0∞) ≤ fullDim μ := by
  unfold fullDim
  refine le_iInf fun E => le_iInf fun _ => le_iInf fun he => dim_positive_inter (μ := μ) ?_
  rw [inter_comm, ← Set.diff_compl, measure_diff_null he]
  exact h

theorem le_positive_of_regular {μ : Measure X} {s : ℝ≥0}
    (h : μ (regular μ s)ᶜ = 0) : (s : ℝ≥0∞) ≤ positiveDim μ := by
  unfold positiveDim
  refine le_iInf fun E => le_iInf fun _ => le_iInf fun he => dim_positive_inter (μ := μ) ?_
  rw [← Set.diff_compl, measure_diff_null h]
  exact he

omit [BorelSpace X] in
theorem all_regular_zero (μ : Measure X) [IsProbabilityMeasure μ] :
    regular μ 0 = univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨1, zero_lt_one, ?_⟩
  intro r _ _
  rw [NNReal.coe_zero, ENNReal.rpow_zero]
  exact prob_le_one

variable [SecondCountableTopology X]

theorem regular_positive {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ≥0}
    (h : (s : ℝ≥0∞) < fullDim μ) : μ (regular μ s) ≠ 0 := by
  intro hz
  have hfull : μ (regular μ s)ᶜᶜ = 0 := by simpa
  have up : fullDim μ ≤ dimH (regular μ s)ᶜ :=
    iInf_le_of_le (regular μ s)ᶜ
      (iInf_le_of_le (measurable_regular μ s).compl (iInf_le _ hfull))
  exact (not_le.mpr h) (up.trans (dim_bad μ s))

theorem regular_full {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ≥0}
    (h : (s : ℝ≥0∞) < positiveDim μ) : μ (regular μ s)ᶜ = 0 := by
  by_contra hz
  have up : positiveDim μ ≤ dimH (regular μ s)ᶜ :=
    iInf_le_of_le (regular μ s)ᶜ
      (iInf_le_of_le (measurable_regular μ s).compl (iInf_le _ hz))
  exact (not_le.mpr h) (up.trans (dim_bad μ s))

end ProductRates
