import PDPowerMass

/-! # The Hausdorff bound for any finite nonempty set of copies -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem repeated_balls {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {s t : ℝ≥0} {x : X} {y : ι → Y}
    (ha : ∀ i, (x,y i) ∈ regular (μ.prod ν) s)
    (hb : y ∈ regular (copies ι ν) t) :
    (x,y) ∈ regular (μ.prod (copies ι ν)) (s + t * share (Fintype.card ι)) := by
  classical
  unfold regular at ha
  simp only [Set.mem_setOf_eq] at ha
  choose R hR hl using ha
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image R Finset.univ_nonempty
  refine ⟨min B (R i), lt_min hB (hR _), ?_⟩
  intro r hr h
  have h₁ (j : ι) := hl j r hr (lt_of_lt_of_le (lt_min_iff.mp h).2
    (hi _ (Finset.mem_univ j)))
  have h₂ := hb r hr (lt_min_iff.mp h).1
  simp only [copies, ← closedBall_prod_same, Measure.prod_prod,
    Measure.pi_closedBall _ _ hr] at h₁ h₂ ⊢
  exact many_bound _ _ (fun a => ν (closedBall (y a) r)) _ _ h₁ h₂

variable [SecondCountableTopology X] [BorelSpace X]
variable [SecondCountableTopology Y] [BorelSpace Y]

/-- The mixed-product dimension inequality with coefficient (k−1)/k.
It applies to arbitrary metric factors, themselves possibly products. -/
theorem repeat_many (ι : Type*) [Fintype ι] [Nonempty ι]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fullDim (μ.prod ν) + positiveDim (copies ι ν) * (share (Fintype.card ι) : ℝ≥0∞) ≤
      fullDim (μ.prod (copies ι ν)) := by
  letI : IsProbabilityMeasure (copies ι ν) := by unfold copies; infer_instance
  let w : ℝ≥0∞ := share (Fintype.card ι)
  refine approach (f := fun a => a + positiveDim (copies ι ν) * w)
    (continuous_id.add continuous_const) ?_
  intro s hs
  refine approach (f := fun b => (s : ℝ≥0∞) + b * w)
    (continuous_const.add (ENNReal.continuous_mul_const ENNReal.coe_ne_top)) ?_
  intro t ht
  have h := copy_many (measurable_regular _ _) (full_regular_or_zero _ hs)
    (positive_regular_or_zero _ ht) (fun _ _ ha hb => repeated_balls ha hb)
  simpa only [ENNReal.coe_add, ENNReal.coe_mul] using le_full_of_regular h

end ProductRates
