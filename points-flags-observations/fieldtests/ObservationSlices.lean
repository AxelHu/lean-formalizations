import ObservationPrefix

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory
namespace ExactA.Strict
open FlagRecovery.Decoder FlagRecovery.Barrier.Address
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask
open FlagRecovery.Stopped FlagRecovery.Decoder.PairCost
namespace Future

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]

theorem sum_slices (r : Measure Ω) {N : Ω → ℕ} (hN : Measurable N)
    {s : Set Ω} (hs : MeasurableSet s) :
    r s = ∑' n : ℕ, r {w | N w = n ∧ w ∈ s} := by
  have he : s = ⋃ n, {w | N w = n ∧ w ∈ s} := by
    ext w
    simp only [mem_iUnion, mem_setOf_eq, exists_eq_left']
  have hd : Pairwise (Function.onFun Disjoint fun n => {w | N w = n ∧ w ∈ s}) := by
    intro i j h
    exact Set.disjoint_left.mpr fun _ ha hb => h (ha.1.symm.trans hb.1)
  conv => lhs; rw [he]
  exact measure_iUnion hd fun n => (measurableSet_eq_fun hN measurable_const).inter hs

theorem cut_rectangle (p : Measure A) [IsProbabilityMeasure p] (n : ℕ)
    {U : Set (Fin n → A)} (hu : MeasurableSet U)
    {V : Set (ℕ → A)} (hv : MeasurableSet V) :
    iid p {w | takeWord n w ∈ U ∧ tailSeq n w ∈ V} =
      iid p {w | takeWord n w ∈ U} * iid p V := by
  obtain ⟨P, hP, hs⟩ := split_iid p n
  have h := congrArg Measure.fst hs
  rw [Measure.fst_map_prodMk (measurable_tailSeq n), Measure.fst_prod] at h
  have hrect := congrArg (fun r : Measure _ => r (U ×ˢ V)) hs
  dsimp only at hrect
  rw [Measure.map_apply ((measurable_takeWord n).prodMk (measurable_tailSeq n)) (hu.prod hv),
    Measure.prod_prod, ← h, Measure.map_apply (measurable_takeWord n) hu] at hrect
  exact hrect

theorem measurable_shift {N : (ℕ → A) → ℕ} (hN : Measurable N) :
    Measurable (fun w => tailSeq (N w) w) := by
  have h : Measurable (fun z : ℕ × (ℕ → A) => tailSeq z.1 z.2) :=
    measurable_from_prod_countable_right fun n => measurable_tailSeq n
  exact h.comp (hN.prodMk measurable_id)

end Future

end ExactA.Strict
end
