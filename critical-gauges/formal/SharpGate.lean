import SharpCrossings

/-!
## A fresh covector at a first hitting time

The history and the future covector are independent at each fixed endpoint.
The crossing need only be measurable with respect to the history. The
uniform estimate on a single vector is upgraded to every matrix without
requiring a measurable choice of a leading singular vector.
-/

noncomputable section
open Filter Topology ProbabilityTheory MeasureTheory
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω Z Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [MeasurableSpace Y] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Use a product law at a deterministic endpoint, then restrict the past
to the first crossing. The final exceptional set need not be independent. -/
theorem gate {X : Ω → Z} {F : Ω → Y} {A : Set Z} {G : Set (Z × Y)} {U : Set Ω}
    (xm : Measurable X) (fm : Measurable F) (ind : IndepFun X F μ)
    (am : MeasurableSet A) (gm : MeasurableSet G)
    (hit : ∀ x ∈ A, 1 ≤ 2 * μ.map F (Prod.mk x ⁻¹' G))
    (inc : ∀ᵐ ω ∂μ, X ω ∈ A → (X ω,F ω) ∈ G → ω ∈ U) :
    μ (X ⁻¹' A) ≤ 2 * μ (X ⁻¹' A ∩ U) := by
  let B := Prod.fst ⁻¹' A ∩ G
  have bm : MeasurableSet B := (measurable_fst am).inter gm
  have lower : μ.map X A ≤ 2 * (μ.map X).prod (μ.map F) B := by
    rw [Measure.prod_apply bm, ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_indicator_one am]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      exact (hit x h).trans (mul_le_mul_of_nonneg_left
        (measure_mono fun y hy => ⟨h,hy⟩) (by positivity))
    · rw [Set.indicator_of_notMem h]
      exact zero_le _
  rw [Measure.map_apply xm am, ← (indepFun_iff_map_prod_eq_prod_map_map
    xm.aemeasurable fm.aemeasurable).mp ind,
    Measure.map_apply (xm.prodMk fm) bm] at lower
  refine lower.trans (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) (by positivity))
  filter_upwards [inc] with ω hw h
  exact ⟨h.1,hw h.1 h.2⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Uniform transversality, written homogeneously so that unit
representatives need not be selected measurably. -/
def transverse [MeasurableSpace (V →L[ℝ] ℝ)] (ν : Measure (V →L[ℝ] ℝ)) (δ : ℝ) : Prop :=
  ∀ v : V, 1 ≤ 2 * ν {f | δ * ‖v‖ ≤ |f v|}

theorem matrix_probe [MeasurableSpace (V →L[ℝ] ℝ)]
    {ν : Measure (V →L[ℝ] ℝ)} {δ : ℝ} (pos : 0 < δ) (tr : transverse ν δ)
    (B : V →L[ℝ] V) :
    1 ≤ 2 * ν {f | (δ/2) * ‖B‖ ≤ ‖f.comp B‖} := by
  by_cases zero : B = 0
  · apply (tr 0).trans
    exact mul_le_mul_of_nonneg_left (measure_mono (by simp [zero])) (by positivity)
  have bp := norm_pos_iff.mpr zero
  obtain ⟨v,hv⟩ : ∃ v, (‖B‖/2) * ‖v‖ < ‖B v‖ := by
    by_contra! small
    exact (half_lt_self bp).not_ge (B.opNorm_le_bound (by positivity) small)
  have pv : 0 < ‖v‖ := by
    by_contra! h
    have e := norm_eq_zero.mp (le_antisymm h (norm_nonneg v))
    simp [e] at hv
  apply (tr (B v)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measure_mono
  intro f hf
  change δ * ‖B v‖ ≤ |f (B v)| at hf
  apply le_of_mul_le_mul_right _ pv
  have bound := (f.comp B).le_opNorm v
  rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs] at bound
  linarith only [hf, bound, mul_lt_mul_of_pos_left hv pos]

/-- The transposed walk transports a backwards covector from the endpoint
to the initial time. A large loss and a successful probe force a small
pairing there. All logarithms use natural units. -/
theorem small_pair {x : V} {B : V →L[ℝ] V} {f : V →L[ℝ] ℝ} {t δ p : ℝ}
    (hp : 0 < p) (hd : 0 < δ) (bx : 0 < ‖B x‖)
    (unit : ‖f‖ ≤ 1) (transport : p * ‖f.comp B‖ = |f (B x)|)
    (large : t < Real.log ‖B‖ - Real.log ‖B x‖)
    (probe : δ * ‖B‖ ≤ ‖f.comp B‖) :
    t < -Real.log p - Real.log δ := by
  have nz : 0 < ‖B‖ := by
    apply norm_pos_iff.mpr
    intro e
    simp [e] at bx
  have le : p * (δ * ‖B‖) ≤ ‖B x‖ := by
    refine (mul_le_mul_of_nonneg_left probe hp.le).trans ?_
    rw [transport, ← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) unit)
  have b := Real.log_le_log (by positivity : 0 < p * (δ * ‖B‖)) le
  rw [Real.log_mul hp.ne' (by positivity), Real.log_mul hd.ne' nz.ne'] at b
  linarith

end FlagRecovery.Barrier.Passage.Sharp
end
