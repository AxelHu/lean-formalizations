import ObservationAttach
import ObservationStep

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

/-- Equality with the actual experiment, for every proposed initial
transformation. The fresh sample replaces only the unused suffix. -/
theorem AtCut.actual (h : AtCut p N C) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (g : G) :
    (iid p).map (fun w => (C w, g • v w)) =
      ((iid p).prod ((iid p).map v)).map
        (fun z => (C z.1, g • productAt L (N z.1) z.1 • z.2)) := by
  have hm : Measurable (fun z : (H × G) × (ℕ → A) =>
      (z.1.1, g • z.1.2 • v z.2)) :=
    measurable_fst.fst.prodMk (measurable_const.smul (measurable_fst.snd.smul
      (hv.comp measurable_snd)))
  have hobs := (h.attach hL).resample hm
  have hr := Measure.map_prod_map (iid p) (iid p) measurable_id hv
  rw [Measure.map_id] at hr
  have hu := measurable_stopped hL h.length_meas
  have hout : Measurable (fun z : (ℕ → A) × Y =>
      (C z.1, g • productAt L (N z.1) z.1 • z.2)) :=
    (h.record_meas.comp measurable_fst).prodMk (hold_fixed hu g)
  rw [hr, Measure.map_map hout
    (measurable_id.prodMap hv)]
  refine Eq.trans (Measure.map_congr ?_) hobs
  filter_upwards [realization he N] with w hw
  exact congrArg (fun y => (C w, g • y)) hw

theorem AtCut.ac (h : AtCut p N C) (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (step : ∀ᵐ a ∂p, good ((iid p).map v) (L a))
    {g : G} (hg : good ((iid p).map v) g) :
    (iid p).map (fun w => (C w, g • v w)) ≪ ((iid p).map C).prod ((iid p).map v) := by
  let μ := (iid p).map v
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hv.aemeasurable
  have hu := measurable_stopped hL h.length_meas
  have hall := (all_lengths step).mono fun w hw => hw (N w)
  have hd := (forward hu hall hg).map (h.record_meas.prodMap (measurable_id : Measurable (id : Y → Y)))
  rw [Measure.map_map (h.record_meas.prodMap measurable_id)
    (measurable_fst.prodMk (hold_fixed hu g)), ← Measure.map_prod_map _ _ h.record_meas
      measurable_id, Measure.map_id] at hd
  rw [h.actual hL hv he]
  exact hd

end Future

end ExactA.Strict
end
