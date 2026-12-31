import ObservationFuture

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict

open FlagRecovery.Stopped

namespace Future

variable {A G H Y X : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace Y] [Monoid G] [MulAction G Y] [MeasurableSMul₂ G Y]
  [MeasurableSpace.CountablyGenerated Y] [MeasurableSpace.CountablyGenerated H]
  [TopologicalSpace X] [SecondCountableTopology X]

/-- One-sided nonsingularity of a typical step and of the disclosed
future product suffices. There is no integrability assumption on the
log density of the longer observation. -/
theorem countable_future (p : Measure A) [IsProbabilityMeasure p]
    (μ : Measure Y) [IsProbabilityMeasure μ] (q : Measure H) [IsProbabilityMeasure q]
    {L : A → G} {U : H → G} (hL : Measurable L) (hU : Measurable U)
    (step : ∀ᵐ a ∂p, good μ (L a)) (word : ∀ᵐ h ∂q, good μ (U h))
    (chart : A → X) {s : Set A} (hs : ∀ᵐ a ∂p, a ∈ s)
    (test : ∀ a ∈ s, Separates (law (q.prod μ) (measurable_observe hL hU)) chart s a) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t := by
  refine countable_support chart (q.prod μ) ?_ hs test
  rw [← Measure.compProd_const (μ := p) (ν := q.prod μ)]
  apply Measure.AbsolutelyContinuous.compProd Measure.AbsolutelyContinuous.rfl
  filter_upwards [step] with a ha
  rw [law_apply, Kernel.const_apply]
  exact forward hU word ha

theorem annular_future (p : Measure A) [IsProbabilityMeasure p]
    (μ : Measure Y) [IsProbabilityMeasure μ] (q : Measure H) [IsProbabilityMeasure q]
    {L : A → G} {U : H → G} (hL : Measurable L) (hU : Measurable U)
    (step : ∀ᵐ a ∂p, good μ (L a)) (word : ∀ᵐ h ∂q, good μ (U h))
    (chart : A → X) {s : Set A} (hs : ∀ᵐ a ∂p, a ∈ s)
    (test : AnnularTest (law (q.prod μ) (measurable_observe hL hU)) chart s) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t :=
  countable_future p μ q hL hU step word chart hs test.separates

end Future

end ExactA.Strict
end
