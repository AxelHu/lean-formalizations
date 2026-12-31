import ObservationSlices

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A H : Type*} [MeasurableSpace A] [MeasurableSpace H]

/-- A finite record read from the stream. Its length need not have
finite expectation. On null sets both the record and the length may
use arbitrary measurable fallback values. -/
structure AtCut (p : Measure A) [IsProbabilityMeasure p]
    (N : (ℕ → A) → ℕ) (C : (ℕ → A) → H) : Prop where
  length_meas : Measurable N
  record_meas : Measurable C
  read_at : ∀ n : ℕ, ∃ (U : Set (Fin n → A)) (f : (Fin n → A) → H),
    MeasurableSet U ∧ Measurable f ∧
    ∀ᵐ w ∂iid p, (N w = n ↔ takeWord n w ∈ U) ∧ (N w = n → C w = f (takeWord n w))

variable {p : Measure A} [IsProbabilityMeasure p] {N : (ℕ → A) → ℕ} {C : (ℕ → A) → H}

theorem AtCut.rectangle (h : AtCut p N C)
    {S : Set H} (hs : MeasurableSet S) {V : Set (ℕ → A)} (hv : MeasurableSet V)
    (n : ℕ) :
    iid p {w | N w = n ∧ C w ∈ S ∧ tailSeq (N w) w ∈ V} =
      iid p {w | N w = n ∧ C w ∈ S} * iid p V := by
  obtain ⟨U, f, hu, hf, ha⟩ := h.read_at n
  have hmem : ∀ᵐ w ∂iid p, (N w = n ∧ C w ∈ S) ↔ takeWord n w ∈ U ∩ f ⁻¹' S := by
    filter_upwards [ha] with w hw
    exact ⟨fun ⟨hn, hw'⟩ => ⟨hw.1.mp hn, by simpa only [mem_preimage, ← hw.2 hn] using hw'⟩,
      fun ⟨hu', hw'⟩ => ⟨hw.1.mpr hu', by rw [hw.2 (hw.1.mpr hu')]; exact hw'⟩⟩
  have hx := cut_rectangle p n (hu.inter (hs.preimage hf)) hv
  refine Eq.trans (measure_congr ?_) (hx.trans (congrArg (· * iid p V) (measure_congr ?_)))
  · filter_upwards [hmem] with w hw
    apply propext
    change (N w = n ∧ C w ∈ S ∧ tailSeq (N w) w ∈ V) ↔
      takeWord n w ∈ U ∩ f ⁻¹' S ∧ tailSeq n w ∈ V
    rw [← hw, and_assoc]
    exact and_congr_right fun hn => by rw [hn]
  · filter_upwards [hmem] with w hw
    exact propext hw.symm

theorem AtCut.independent (h : AtCut p N C) :
    (iid p).map (fun w => (C w, tailSeq (N w) w)) =
      ((iid p).map C).prod (iid p) := by
  haveI : IsProbabilityMeasure ((iid p).map C) :=
    Measure.isProbabilityMeasure_map h.record_meas.aemeasurable
  apply Eq.symm
  apply Measure.prod_eq
  intro S V hs hv
  have hm := h.record_meas.prodMk (measurable_shift h.length_meas)
  rw [Measure.map_apply hm (hs.prod hv), Measure.map_apply h.record_meas hs,
    sum_slices _ h.length_meas ((hs.prod hv).preimage hm),
    sum_slices _ h.length_meas (hs.preimage h.record_meas), ← ENNReal.tsum_mul_right]
  exact tsum_congr (h.rectangle hs hv)

end Future

end ExactA.Strict
end
