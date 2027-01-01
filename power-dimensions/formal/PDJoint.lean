import PDWitness

/-! # A dimension inequality with positive events in two blocks -/


open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
variable {ι : Type*} [Fintype ι] [Nonempty ι]


theorem joint_balls {ρ : Measure Z} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s p t : ℝ≥0} {z : Z} {x : X} {y : ι → Y}
    (hp : z ∈ regular ρ p)
    (ha : ∀ i, (x,y i) ∈ regular (μ.prod ν) s)
    (hb : (z,y) ∈ regular (ρ.prod (copies ι ν)) t) :
    (z,x,y) ∈ regular (ρ.prod (μ.prod (copies ι ν)))
      (s + p / Fintype.card ι + t * share (Fintype.card ι)) := by
  classical
  letI : IsProbabilityMeasure (copies ι ν) := by unfold copies; infer_instance
  unfold regular at ha
  simp only [Set.mem_setOf_eq] at ha
  choose R hR hl using ha
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hb⟩ := hb
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image R Finset.univ_nonempty
  refine ⟨min A (min B (R i)), lt_min hA (lt_min hB (hR _)), ?_⟩
  intro r hr h
  rcases lt_min_iff.mp h with ⟨h₀,h⟩
  have hp' := hp r hr h₀
  have h₁ (j : ι) := hl j r hr (lt_of_lt_of_le (lt_min_iff.mp h).2
    (hi _ (Finset.mem_univ j)))
  have h₂ := hb r hr (lt_min_iff.mp h).1
  simp only [copies, ← closedBall_prod_same, Measure.prod_prod,
    Measure.pi_closedBall _ _ hr] at h₁ h₂ ⊢
  exact witness_bound _ _ _ (fun a => ν (closedBall (y a) r)) _ _ _ hp' h₁ h₂

variable [SecondCountableTopology X] [BorelSpace X]
variable [SecondCountableTopology Y] [BorelSpace Y]
variable [SecondCountableTopology Z] [BorelSpace Z]

/-- The joint term is a lower Hausdorff dimension on Z × Y^k; both other
dimensions are upper ones. The distinction matters already in order seven. -/
theorem joint_repeat (ι : Type*) [Fintype ι] [Nonempty ι]
    (ρ : Measure Z) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fullDim (μ.prod ν) + fullDim ρ / Fintype.card ι +
        positiveDim (ρ.prod (copies ι ν)) * (share (Fintype.card ι) : ℝ≥0∞) ≤
      fullDim (ρ.prod (μ.prod (copies ι ν))) := by
  letI : IsProbabilityMeasure (copies ι ν) := by unfold copies; infer_instance
  let w : ℝ≥0∞ := share (Fintype.card ι)
  let k := Fintype.card ι
  have hn : k ≠ 0 := Fintype.card_pos.ne'
  have hk : (↑(Fintype.card ι) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn
  refine approach (f := fun a => a + fullDim ρ / k + positiveDim (ρ.prod (copies ι ν)) * w)
    ((continuous_id.add continuous_const).add continuous_const) ?_
  intro s hs
  refine approach (f := fun a => (s : ℝ≥0∞) + a / k + positiveDim (ρ.prod (copies ι ν)) * w)
    ((continuous_const.add (ENNReal.continuous_div_const _ (by simp [hn]))).add continuous_const) ?_
  intro p hp
  refine approach (f := fun b => (s : ℝ≥0∞) + p / (k : ℝ≥0∞) + b * w)
    (continuous_const.add (ENNReal.continuous_mul_const ENNReal.coe_ne_top)) ?_
  intro t ht
  have h := copy_with_witness (full_regular_or_zero ρ hp)
    (measurable_regular _ _) (full_regular_or_zero (μ.prod ν) hs)
    (positive_regular_or_zero (ρ.prod (copies ι ν)) ht)
    (fun _ _ _ ha hb hc => joint_balls ha hb hc)
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div hk,
    ENNReal.coe_natCast] using le_full_of_regular h

end ProductRates
