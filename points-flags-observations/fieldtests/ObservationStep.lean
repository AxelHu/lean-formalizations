import ObservationPrefix
import ObservationPrice

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G]
    [MeasurableSpace Y] [Monoid G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G} {v : (ℕ → A) → Y}

theorem first_joint (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    (iid p).map (fun w => (first w, v w)) =
      (p.prod ((iid p).map v)).map (fun z => (z.1, L z.1 • z.2)) := by
  have cut : (iid p).map (fun w => (first w, tailSeq 1 w)) = p.prod (iid p) := by
    rw [← Measure.prod_swap, ← peel, Measure.map_map measurable_swap
      ((measurable_tailSeq 1).prodMk (measurable_pi_apply 0))]
    rfl
  have hx := Measure.map_prod_map p (iid p) measurable_id hv
  rw [Measure.map_id, ← cut, Measure.map_map (measurable_id.prodMap hv)
    (measurable_first.prodMk (measurable_tailSeq 1))] at hx
  have hm : Measurable (fun z : A × Y => (z.1, L z.1 • z.2)) :=
    measurable_fst.prodMk ((hL.comp measurable_fst).smul measurable_snd)
  rw [hx, Measure.map_map hm ((measurable_id.prodMap hv).comp
    (measurable_first.prodMk (measurable_tailSeq 1)))]
  apply Measure.map_congr
  filter_upwards [he] with w hw
  exact congrArg (Prod.mk (first w)) hw

/-- A finite price for the single visible point implies nonsingularity
of the step, without any integrability estimate for longer experiments. -/
theorem step_of_finite [StandardBorelSpace Y] [Nonempty Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] {m : A → M}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v ≠ ∞) :
    ∀ᵐ a ∂p, good ((iid p).map v) (L a) := by
  have sub := joint_ac hv (measurable_marks hm) measurable_first hi
  rw [first_law, first_joint hL hv he] at sub
  haveI : IsProbabilityMeasure ((iid p).map v) :=
    Measure.isProbabilityMeasure_map hv.aemeasurable
  exact dominated ((hL.comp measurable_fst).smul measurable_snd) sub

end Future

end ExactA.Strict
end
