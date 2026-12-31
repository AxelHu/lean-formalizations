import Wagers.Rates

/-! # Ambient capacity with no prior finiteness of the information -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Wagers
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked

section Ambient

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem ambient {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {Z : Ω → E} {β : ℝ}
    (h : ∀ κ : Kernel Y E, IsMarkovKernel κ →
      ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id β (Z x)) : β ≤ finrank ℝ E := by
  let ρ := Measure.addHaar (G := E)
  let c := ρ (ball 0 1)
  have hc : c ≠ 0 := (measure_ball_pos ρ 0 zero_lt_one).ne'
  have hf : c ≠ ∞ := measure_ball_ne_top
  let τ := fun z : E ↦ c⁻¹ • ρ.restrict (ball z 1)
  have ha (z : E) : ∀ᵐ x ∂μ, Mesh.Lower (τ z) id β (Z x) := by
    haveI : IsProbabilityMeasure (τ z) := by
      constructor
      rw [show τ z = c⁻¹ • ρ.restrict (ball z 1) from rfl,Measure.smul_apply,
        Measure.restrict_apply_univ,smul_eq_mul,Measure.addHaar_ball_center]
      exact ENNReal.inv_mul_cancel hc hf
    exact h (Kernel.const Y (τ z)) inferInstance
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense E
  haveI : Countable (↥s) := hs.to_subtype
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr (fun z : s ↦ ha z)).exists
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp (hd (Z x)) 1 zero_lt_one
  obtain ⟨δ,hδ,hi⟩ := Metric.isOpen_iff.mp isOpen_ball (Z x) (mem_ball.mpr hz')
  by_contra! hb
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have ep : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < min δ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ zero_lt_one))] with r h₁ h₂
    exact ⟨h₁,h₂⟩
  obtain ⟨r,hr,hr₀,hr'⟩ := ((hx ⟨z,hz⟩ a ha').and ep).exists
  obtain ⟨hrd,hr₁⟩ := lt_min_iff.mp hr'
  change (c⁻¹ • ρ.restrict (ball z 1)) (ball (Z x) r) ≤ ENNReal.ofReal (r^a) at hr
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr ((ball_subset_ball hrd.le).trans hi),Measure.addHaar_ball_of_pos ρ _ hr₀,
    mul_comm _ c,← mul_assoc,ENNReal.inv_mul_cancel hc hf,one_mul,
    ← Real.rpow_natCast] at hr
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
    (Real.rpow_lt_rpow_of_exponent_gt hr₀ hr₁ ha)).not_ge hr

end Ambient

section Capacity

open LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {Ω Y A V : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {T : Ω → Ω} {Z : Ω → V} {K : Kernel Y A}
    {M : (Y × A) × V → V} {G : ℕ → (Y × V) × A → ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y]
  [StandardBorelSpace A] [Nonempty A]
open Module
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
    {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    {proj : V → B} {U : Ω → B} {q c e : ℝ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem one (D : Record μ v T a) (ht : Ergodic T μ) (hm : Measurable M)
    (hu : Measurable U) (hp : Measurable proj)
    (h : Tracks μ T v a M Z proj U q) (hq : 0 < q)
    (hc : ENNReal.ofReal c ≤ channel μ v U a (posterior μ v a)) (hc' : 0 < c)
    (κ : Kernel Y V) [IsMarkovKernel κ] :
    ∀ᵐ x ∂μ, Mesh.Lower (κ (v x)) id (q*c) (Z x) := by
  have hd : DisjointTimes (fun _ : Unit ↦ 0) (fun _ ↦ q) q :=
    ⟨fun _ ↦ le_rfl,fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim⟩
  have hh := weighted (B := fun _ : Unit ↦ B)
    (c := fun _ ↦ c) (proj := fun _ ↦ proj) (U := fun _ ↦ U)
    D ht hm hd (fun _ ↦ le_rfl) (fun _ ↦ hq) (fun _ ↦ hu) (fun _ ↦ hp)
    (fun _ ↦ h) (fun _ ↦ hc) (by simpa using mul_pos hq hc') κ
  simpa using hh

lemma gap {d : ℝ} (hd : 0 ≤ d) (hc : d * max 0 e < c) :
    ∃ q : ℝ, 0 < q ∧ e*q < 1 ∧ d < q*c := by
  have hp := (mul_nonneg hd (le_max_left _ _)).trans_lt hc
  by_cases he : 0 < e
  · rw [max_eq_right he.le] at hc
    have hh : d / c < 1 / e := (div_lt_div_iff₀ hp he).mpr (by simpa using hc)
    obtain ⟨q,hq,hq'⟩ := exists_between hh
    exact ⟨q,(div_nonneg hd hp.le).trans_lt hq,(lt_div_iff₀' he).mp hq',
      (div_lt_iff₀ hp).mp hq⟩
  obtain ⟨q,hq⟩ := exists_gt (d/c)
  have hq' := (div_nonneg hd hp.le).trans_lt hq
  exact ⟨q,hq',(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt he) hq'.le).trans_lt zero_lt_one,
    (div_lt_iff₀ hp).mp hq⟩

theorem ceiling (D : Record μ v T a) (ht : Ergodic T μ) (hm : Measurable M)
    (hu : Measurable U) (hp : Measurable proj)
    (h : ∀ q, 0 < q → e*q < 1 → Tracks μ T v a M Z proj U q) :
    channel μ v U a (posterior μ v a) ≤
      ENNReal.ofReal ((finrank ℝ V:ℝ) * max 0 e) := by
  by_contra! hn
  let d := (finrank ℝ V:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hd' : 0 ≤ d * max 0 e := mul_nonneg hd (le_max_left _ _)
  obtain ⟨c,_,hc,hc'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hn
  have h₀ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd').mp hc
  obtain ⟨q,hq,he,hq'⟩ := gap hd h₀
  exact hq'.not_ge (ambient (fun κ _ ↦ one D ht hm hu hp (h q hq he)
    hq hc'.le (hd'.trans_lt h₀) κ))

end Capacity

end Wagers
end
