import ObservationRecord
import ObservationEssential

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A H G Y : Type*} [MeasurableSpace A] [MeasurableSpace H]
    [MeasurableSpace G] [Monoid G] [MeasurableMul₂ G]
    [MeasurableSpace Y] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {N : (ℕ → A) → ℕ} {C : (ℕ → A) → H}
    {L : A → G} {v : (ℕ → A) → Y}

variable [MeasurableSpace.CountablyGenerated Y]
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

theorem AtCut.rare [MeasurableSpace.CountablyGenerated H]
    (h : AtCut p N C) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (step : ∀ᵐ a ∂p, good ((iid p).map v) (L a)) (chart : A → X) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, Gap p (record p hL hv h.record_meas) chart a → a ∈ t := by
  haveI : IsProbabilityMeasure ((iid p).map v) :=
    Measure.isProbabilityMeasure_map hv.aemeasurable
  haveI : IsProbabilityMeasure ((iid p).map C) :=
    Measure.isProbabilityMeasure_map h.record_meas.aemeasurable
  exact essential_support _ chart _ (record_ac h hL hv he step)

omit [MeasurableSpace.CountablyGenerated Y] [IsProbabilityMeasure p] [SecondCountableTopology X] in
theorem of_annuli {κ : Kernel A Y} {chart : A → X} {s : Set A}
    (hs : ∀ᵐ a ∂p, a ∈ s) (ht : AnnularTest κ chart s) :
    ∀ᵐ a ∂p, Gap p κ chart a := by
  filter_upwards [hs] with a ha
  obtain ⟨U, ε, ho, hu, hp, he⟩ := ht.separates a ha
  exact ⟨U, ε, ho, hu, hp, hs.mono fun b hb => he b hb⟩

theorem exceptional [StandardBorelSpace A]
    (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (step : ∀ᵐ a ∂p, good ((iid p).map v) (L a))
    (chart : A → X)
    : ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, ∀ n,
      Gap p (record p hL hv (measurable_takeWord n)) chart a → a ∈ t := by
  choose t ht he' using fun n => (fixed p n).rare hL hv he step chart
  refine ⟨⋃ n, t n, countable_iUnion ht, ?_⟩
  filter_upwards [ae_all_iff.mpr he'] with a hh
  exact fun n hn => mem_iUnion.mpr ⟨n, hh n hn⟩

/-- The horizon and local gap can both be chosen separately for each
centre. No measurable choice and no common exceptional set for the
alternatives are needed. -/
theorem windows [StandardBorelSpace A]
    (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (step : ∀ᵐ a ∂p, good ((iid p).map v) (L a))
    (chart : A → X)
    (test : ∀ᵐ a ∂p, ∃ n, Gap p (record p hL hv (measurable_takeWord n)) chart a) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t := by
  obtain ⟨t, ht, h⟩ := exceptional hL hv he step chart
  refine ⟨t, ht, ?_⟩
  filter_upwards [test, h] with a ha hh
  obtain ⟨n, hn⟩ := ha
  exact hh n hn

end Future

end ExactA.Strict
end
