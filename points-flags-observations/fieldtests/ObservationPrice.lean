import ObservationChannel
import Strict.Boundary

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A Ω M Y : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace M]
  [Subsingleton M] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- On a trivial side record the reference posterior is constant,
including off the support. -/
theorem singleton_posterior {r : Measure Ω} [IsProbabilityMeasure r]
    {v : Ω → Y} (hv : Measurable v) {c : Ω → M} (hc : Measurable c) (m : M) :
    posterior r c v m = r.map v := by
  let η := posterior r c v
  have e : η = Kernel.const M (η m) := by
    ext b s
    rw [Kernel.const_apply, Subsingleton.elim b m]
  have h := congrArg Measure.snd (joint_posterior (μ := r) (v := c) hv)
  haveI : IsProbabilityMeasure (r.map c) := Measure.isProbabilityMeasure_map hc.aemeasurable
  change _ = (r.map c ⊗ₘ η).snd at h
  rw [Measure.snd_map_prodMk hc, e, Measure.compProd_const, Measure.snd_prod] at h
  exact h.symm

theorem joint_ac {r : Measure Ω} [IsProbabilityMeasure r]
    {v : Ω → Y} (hv : Measurable v) {c : Ω → M} (hc : Measurable c)
    {a : Ω → A} (ha : Measurable a) (hi : excess r c a v ≠ ∞) :
    r.map (fun x => (a x, v x)) ≪ (r.map a).prod (r.map v) := by
  have sub := (klDiv_ne_top_iff.mp hi).1
  have e : (posterior r c v).comap (Prod.fst : M × A → M) measurable_fst =
      Kernel.const _ (r.map v) := by
    ext z s
    rw [Kernel.comap_apply, Kernel.const_apply, singleton_posterior hv hc]
  rw [e,Measure.compProd_const] at sub
  have h := sub.map (measurable_snd.prodMap (measurable_id : Measurable (id : Y → Y)))
  rw [Measure.map_map (measurable_snd.prodMap measurable_id) ((hc.prodMk ha).prodMk hv),
    ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id] at h
  have hc' : (r.map (fun x => (c x, a x))).map Prod.snd = r.map a :=
    Measure.snd_map_prodMk hc
  rw [hc'] at h
  exact h

end Future

end ExactA.Strict
end
