import ObservationStopping

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A H Z G : Type*} [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {N : (ℕ → A) → ℕ} {C : (ℕ → A) → H}

theorem fixed (p : Measure A) [IsProbabilityMeasure p] (m : ℕ) :
    AtCut p (fun _ => m) (takeWord m) := by
  refine ⟨measurable_const, measurable_takeWord m, ?_⟩
  intro n
  by_cases e : m = n
  · subst n
    exact ⟨univ, id, MeasurableSet.univ, measurable_id, ae_of_all _ fun _ => by simp⟩
  · obtain ⟨a, _⟩ := (ae_of_all p fun _ => True.intro).exists
    exact ⟨∅, fun _ _ => a, MeasurableSet.empty, measurable_const, ae_of_all _ fun _ => by simp [e]⟩

theorem AtCut.attach [MeasurableSpace G] [Monoid G] [MeasurableMul₂ G]
    (h : AtCut p N C) {L : A → G} (hL : Measurable L) :
    AtCut p N (fun w => (C w, productAt L (N w) w)) := by
  refine ⟨h.length_meas, h.record_meas.prodMk (measurable_stopped hL h.length_meas), ?_⟩
  intro n
  obtain ⟨U, f, hu, hf, ha⟩ := h.read_at n
  refine ⟨U, fun x => (f x, position L x), hu, hf.prodMk (measurable_position hL n), ?_⟩
  filter_upwards [ha] with w hw
  refine ⟨hw.1, fun hn => ?_⟩
  rw [hw.2 hn, hn]
  rfl

theorem AtCut.resample (h : AtCut p N C)
    {f : H × (ℕ → A) → Z} (hf : Measurable f) :
    (iid p).map (fun w => f (C w, tailSeq (N w) w)) =
      ((iid p).prod (iid p)).map (fun z => f (C z.1, z.2)) := by
  have hx := Measure.map_prod_map (iid p) (iid p) h.record_meas measurable_id
  rw [Measure.map_id] at hx
  have hcut := congrArg (Measure.map f) h.independent
  rw [hx, Measure.map_map hf (h.record_meas.prodMk (measurable_shift h.length_meas)),
    Measure.map_map hf (h.record_meas.prodMap measurable_id)] at hcut
  exact hcut

end Future

end ExactA.Strict
end
