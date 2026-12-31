import ObservationActual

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

omit [MeasurableMul₂ G] in
theorem measurable_read (hL : Measurable L) (hv : Measurable v) (hc : Measurable C) :
    Measurable (fun z : A × (ℕ → A) => (C z.2, L z.1 • v z.2)) :=
  (hc.comp measurable_snd).prodMk ((hL.comp measurable_fst).smul (hv.comp measurable_snd))

/-- A kernel on the physical record, not on resampled words. -/
def record (p : Measure A) [IsProbabilityMeasure p]
    (hL : Measurable L) (hv : Measurable v) (hc : Measurable C) :=
  law (iid p) (measurable_read hL hv hc)

instance record_prob (hL : Measurable L) (hv : Measurable v) (hc : Measurable C) :
    IsMarkovKernel (record p hL hv hc) := by
  unfold record
  infer_instance

omit [MeasurableMul₂ G] in
theorem record_apply (hL : Measurable L) (hv : Measurable v) (hc : Measurable C) (a : A) :
    record p hL hv hc a = (iid p).map (fun w => (C w, L a • v w)) :=
  law_apply _ _ _

theorem record_ac (h : AtCut p N C) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (step : ∀ᵐ a ∂p, good ((iid p).map v) (L a)) :
    ∀ᵐ a ∂p, record p hL hv h.record_meas a ≪ ((iid p).map C).prod ((iid p).map v) := by
  filter_upwards [step] with a ha
  rw [record_apply]
  exact h.ac hL hv he step ha

end Future

end ExactA.Strict
end
