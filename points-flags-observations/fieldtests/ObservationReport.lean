import ObservationRecord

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

variable {Z : Type*} [MeasurableSpace Z] {D : (ℕ → A) → Z}

omit [MeasurableMul₂ G] in
theorem measurable_channel (hv : Measurable v) (hd : Measurable D) :
    Measurable (fun z : G × (ℕ → A) => (D z.2, z.1 • v z.2)) :=
  (hd.comp measurable_snd).prodMk (measurable_fst.smul (hv.comp measurable_snd))

/-- Keep an arbitrary report C on the initial word and its exact
product. The kernel on the future factors through that product alone.
The record D can use any measurable part of the future. -/
theorem AtCut.report (h : AtCut p N C) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (hd : Measurable D) :
    (iid p).map (fun w =>
      ((C w, productAt L (N w) w), D (tailSeq (N w) w), v w)) =
    (iid p).map (fun w => (C w, productAt L (N w) w)) ⊗ₘ
      (law (iid p) (measurable_channel (G := G) hv hd)).comap Prod.snd measurable_snd := by
  let F := fun z : (H × G) × (ℕ → A) => (D z.2, z.1.2 • v z.2)
  have hf : Measurable F :=
    (hd.comp measurable_snd).prodMk (measurable_fst.snd.smul (hv.comp measurable_snd))
  have hk : (law (iid p) (measurable_channel (G := G) hv hd)).comap
      (Prod.snd : H × G → G) measurable_snd = law (iid p) hf := by
    ext z E
    rw [Kernel.comap_apply, law_apply, law_apply]
  have ha := h.attach hL
  haveI : IsProbabilityMeasure ((iid p).map (fun w => (C w, productAt L (N w) w))) :=
    Measure.isProbabilityMeasure_map ha.record_meas.aemeasurable
  rw [hk, law_joint, ← ha.independent,
    Measure.map_map (measurable_fst.prodMk hf) (ha.record_meas.prodMk (measurable_shift h.length_meas))]
  apply Measure.map_congr
  filter_upwards [realization he N] with w hw
  exact congrArg (fun y => ((C w, productAt L (N w) w), D (tailSeq (N w) w), y)) hw

end Future

end ExactA.Strict
end
