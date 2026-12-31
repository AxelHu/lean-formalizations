import Wagers.Fair

/-! # A bounded fair score for ordinary conditional information -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Channel

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}

def channel (μ : Measure Ω) (v : Ω → Y) (Z : Ω → V) (a : Ω → A) (K : Kernel Y A) :=
  let P := μ.map fun x ↦ ((v x,Z x),a x)
  klDiv P (independent P K)

def Fair (K : Kernel Y A) (g : (Y × V) × A → ℝ) : Prop :=
  ∀ y z, (∫⁻ b, mass (g ((y,z),b)) ∂K y) ≤ 1

theorem earn [StandardBorelSpace Y] [StandardBorelSpace A] [MetricSpace V]
    [BorelSpace V] [SecondCountableTopology V] [IsMarkovKernel K]
    (hv : Measurable v) (hz : Measurable Z) (ha : Measurable a)
    {c : ℝ} (hc : Below c (channel μ v Z a K)) :
    ∃ (g : (Y × V) × A → ℝ) (b L : ℝ), Regular g b L ∧ Fair K g ∧
      c < ∫ x, g ((v x,Z x),a x) ∂μ := by
  let P := μ.map fun x ↦ ((v x,Z x),a x)
  have hm := (hv.prodMk hz).prodMk ha
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hm.aemeasurable
  obtain ⟨f,b,L,h,hv'⟩ := test_score (μ := P) (ν := independent P K) hc
  have ht := credit_regular K h
  refine ⟨_,_,_,ht,fun y z ↦ fair K h (y,z),?_⟩
  rw [← mean K h P] at hv'
  exact hv'.trans_eq (integral_map hm.aemeasurable ht.measurable.aestronglyMeasurable)

end Channel

end Wagers
end
