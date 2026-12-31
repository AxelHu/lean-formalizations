import ObservationLocal
import Strict.Boundary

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

/-- The full-measure restriction on the one-step action is imposed once.
The exceptional set on streams is independent of the rule that chooses
the number of steps. -/
theorem all_lengths {p : Measure A} [IsProbabilityMeasure p]
    {μ : Measure Y} {L : A → G} (step : ∀ᵐ a ∂p, good μ (L a)) :
    ∀ᵐ w ∂iid p, ∀ n, good μ (productAt L n w) := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero => exact ae_of_all _ fun w => by simpa [productAt, position] using identity_good (G := G) μ
  | succ n ih =>
    have h : ∀ᵐ w ∂(iid p).map (tailSeq 1), good μ (productAt L n w) := by
      rw [tail_stationary]
      exact ih
    have e : ∀ᵐ a ∂(iid p).map first, good μ (L a) := by
      rw [first_law]
      exact step
    filter_upwards [ae_of_ae_map measurable_first.aemeasurable e,
      ae_of_ae_map (measurable_tailSeq 1).aemeasurable h] with w ha hh
    have hstep : productAt L (n+1) w = L (first w) * productAt L n (tailSeq 1 w) :=
      position_step L _
    rw [hstep]
    exact ha.mul hh

variable [MeasurableMul₂ G]

theorem measurable_stopped {L : A → G} (hL : Measurable L)
    {N : (ℕ → A) → ℕ} (hN : Measurable N) :
    Measurable (fun w => productAt L (N w) w) := by
  have h : Measurable (fun z : ℕ × (ℕ → A) => productAt L z.1 z.2) := by
    apply measurable_from_prod_countable_right
    intro n
    exact measurable_productAt hL n
  exact h.comp (hN.prodMk measurable_id)

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSMul₂ G Y] [MeasurableSpace Y] in
theorem realization {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {L : A → G}
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (N : (ℕ → A) → ℕ) :
    ∀ᵐ w ∂iid p, v w = productAt L (N w) w • v (tailSeq (N w) w) := by
  have h : ∀ᵐ w ∂iid p, ∀ n, v w = productAt L n w • v (tailSeq n w) :=
    ae_all_iff.mpr fun n => equivariant_word he n
  exact h.mono fun w hw => hw (N w)

end Future

end ExactA.Strict
end
