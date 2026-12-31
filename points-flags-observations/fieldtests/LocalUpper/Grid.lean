import LocalUpper.Lists

/-! # Almost sure mass bounds at the retained scales -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace LocalUpper
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past
open Likelihood Mesh

section Rare

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Set Ω} {η : ℝ}

theorem finite_exceptions (hη : 0 < η)
    (h : ∀ᶠ n in atTop, μ (E n) ≤ mass (-η*n) + mass (-η*n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let F := fun n ↦ if N ≤ n then E n else ∅
  let u := fun n : ℕ ↦ ENNReal.ofReal (exp (-η) ^ n)
  have hf : ∀ n, μ (F n) ≤ u n + u n := by
    intro n
    by_cases hn : N ≤ n
    · rw [show F n = E n from if_pos hn]
      have he : u n = mass (-η*n) := by rw [mass,mul_comm,Real.exp_nat_mul]
      rw [he]
      exact hN n hn
    rw [show F n = ∅ from if_neg hn,measure_empty]
    exact zero_le _
  have hs : (∑' n, u n) ≠ ∞ :=
    (summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos hη))).tsum_ofReal_ne_top
  have ht : (∑' n, μ (F n)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hf)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hs,hs⟩
  filter_upwards [ae_eventually_notMem ht] with x hx
  filter_upwards [hx,eventually_ge_atTop N] with n h hn
  rwa [show F n = E n from if_pos hn] at h

end Rare

section Grid

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A]
    {Y : Type*} [MeasurableSpace Y] [Nonempty Y] [StandardBorelSpace Y]
    {v : (ℕ → A) → Y} {U : A × Y → Y}
    {Ξ : Type*} [MeasurableSpace Ξ] {a : Ξ} {d k : ℕ}
    {f : Ξ × Y → Block d} {c : Block k} {η s t : ℝ}
    {G : ℕ → Set (ℕ → A)}

set_option maxHeartbeats 1200000 in
theorem on_enclosures (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (hi : Probe.info (iid p) first v = ENNReal.ofReal s) (hs : 0 ≤ s)
    (hf : Measurable f) (hη : 0 < η)
    (hg : ∀ᶠ n in atTop, MeasurableSet (G n) ∧
      Enclosed c t (slackRate k η) n v f (takeWord n) (Prod.snd ⁻¹' G n) a) :
    ∀ᵐ x ∂iid p, ∀ᶠ n in atTop, x ∈ G n →
      mass (-(s+payment c t+4*η)*n) ≤
        iid p {y | dist (f (a,v y)) (f (a,v x)) < depth t n} := by
  let m : A → Unit := fun _ ↦ ()
  have hm : Measurable m := measurable_const
  have hi' : excess (iid p) (marks m) first v = ENNReal.ofReal s := by
    rw [Probe.trivial_base (measurable_marks hm) measurable_first hv,hi]
  obtain ⟨ha,hb⟩ := prefix_bound hv hU he hm hi' hs (lt_add_of_pos_right s hη)
  let u := s+payment c t+5*η
  let S := fun n ↦ Prod.mk a ⁻¹' (Prod.snd ⁻¹' G n ∩ light (iid p) f v t u η n)
  let E := fun n ↦ {x | x ∈ S n ∧ likelihood p v n x ≤ mass ((s+η)*n)}
  have hr : ∀ᶠ n in atTop, iid p (E n) ≤ mass (-η*n) + mass (-η*n) := by
    filter_upwards [hg,enclosed_cells (E := fun n ↦ Fin n → A) c t u hη hf hv (iid p)]
      with n hg' h
    have hh := h (takeWord n) _ (measurable_snd hg'.1) a hg'.2
    rw [show η-u = -(s+payment c t+4*η) by unfold u; ring] at hh
    have hf' : Measurable (fun y ↦ report f t n (a,y)) :=
      (report_m hf t n).comp (measurable_const.prodMk measurable_id)
    exact rare (u := s) hv (measurable_takeWord n) hf' (ha n) hh
  filter_upwards [hb,finite_exceptions hη hr] with x hx hx'
  filter_upwards [hx,hx'] with n hn hn'
  intro hg'
  have hu : (a,x) ∉ light (iid p) f v t u η n :=
    fun ht ↦ hn' ⟨⟨hg',ht⟩,hn⟩
  unfold light at hu
  rw [mem_setOf_eq,show η-u = -(s+payment c t+4*η) by unfold u; ring] at hu
  refine (lt_of_not_ge hu).le.trans (measure_mono ?_)
  intro y hy
  exact same_address (depth_pos t n) hy

end Grid

end LocalUpper
end
