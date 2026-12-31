import Mesh.Recovery

/-! # A common deterministic sequence of lengths -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Fibres
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.CutRecovery

section AllSlices

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ν : Measure Ξ} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

variable {ι : Type*} [Countable ι] {S : ι → ℕ → Set (Ξ × Ω)}

omit [IsProbabilityMeasure ν] in
/-- One subsequence is enough, also for infinitely many tolerances.
Its choice precedes the choice of reference. -/
theorem common (h : ∀ i, Mesh.Large (ν.prod μ) (S i)) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ᵐ z ∂ν, ∀ i, Mesh.Large μ (fun n ↦ Prod.mk z ⁻¹' S i (N n)) := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  have hx (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ ∀ i, e i ≤ j →
      (ν.prod μ) (S i n)ᶜ ≤ ((2:ℝ≥0∞)⁻¹)^j := by
    have hp : 0 < ((2:ℝ≥0∞)⁻¹)^j :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
    have hfin := (Set.finite_Iic j).preimage (f := e) he.injOn
    have ha : ∀ᶠ n in atTop, ∀ i ∈ e ⁻¹' Iic j,
        (ν.prod μ) (S i n)ᶜ ≤ ((2:ℝ≥0∞)⁻¹)^j := by
      exact hfin.eventually_all.mpr fun i _ ↦
        (h i).tendsto.eventually (ge_mem_nhds hp)
    exact ((eventually_ge_atTop j).and ha).exists
  choose N hN hs using hx
  refine ⟨N,tendsto_atTop_mono hN tendsto_id,ae_all_iff.mpr fun i ↦ ?_⟩
  let D (j : ℕ) := if e i ≤ j then (S i (N j))ᶜ else ∅
  have hd (j : ℕ) : (ν.prod μ) (D j) ≤ ((2:ℝ≥0∞)⁻¹)^j := by
    unfold D
    split
    · exact hs j i ‹_›
    · simp
  have hm := ae_eventually_notMem (ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
    (ENNReal.tsum_le_tsum hd))
  filter_upwards [Measure.ae_ae_of_ae_prod hm] with z hz
  have h₁ (j : ℕ) : MeasurableSet (Prod.mk z ⁻¹' S i (N j)) :=
    (measurable_const.prodMk measurable_id) ((h i).measurable _)
  refine ⟨h₁,Likelihood.discard h₁ ?_⟩
  filter_upwards [hz] with x h
  filter_upwards [h,eventually_ge_atTop (e i)] with j hj he'
  simp only [D,if_pos he'] at hj
  exact not_not.mp hj

end AllSlices

section SlackChoice

variable {r η t q : ℝ}

theorem inner_tolerance (q t : ℝ) (hη : 0 < η) :
    ∃ b : ℚ, 0 < (b : ℝ) ∧ (b : ℝ) < η ∧
      (b : ℝ)/2 - q*(t+b) ≤ η-q*(t+η) := by
  let f (x : ℝ) := x/2 - q*(t+x)
  have h : f η < η-q*(t+η) := by unfold f; linarith
  have hm : ∀ᶠ x in 𝓝[<] η, 0 < x ∧ f x ≤ η-q*(t+η) := by
    have hf : Continuous f := by unfold f; fun_prop
    exact ((eventually_gt_nhds hη).and
      (hf.continuousAt.eventually (ge_mem_nhds h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨y,hy,ht⟩ := (mem_nhdsLT_iff_exists_Ioo_subset.mp hm)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show y < η from hy)
  have hu := ht (show (b : ℝ) ∈ Ioo y η from ⟨hb,hb'⟩)
  exact ⟨b,hu.1,hb',hu.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S U : ℕ → Set Ω}

lemma enlarge (h : Mesh.Large μ S) (hu : ∀ n, MeasurableSet (U n))
    (hs : ∀ n, S n ⊆ U n) : Mesh.Large μ U := by
  refine ⟨hu,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto
    (fun _ ↦ zero_le _) ?_⟩
  exact fun n ↦ measure_mono (compl_subset_compl.mpr (hs n))

lemma subsequence (h : Mesh.Large μ S) {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Mesh.Large μ (fun n ↦ S (N n)) :=
  ⟨fun n ↦ h.measurable (N n),h.tendsto.comp hn⟩

end SlackChoice

end Fibres
end
