import Shorten.Transfer
import Wagers.Intervals

/-! # Ergodic removal of an arbitrary finite measurable factor -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Nested
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical
open Triangles
open Fibres Past

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {W : Ω → ℝ} {q ε : ℝ}

def toll (W : Ω → ℝ) (j : ℕ) (x : Ω) :=
  min 1 ((1/((j:ℝ)+1)) * W x)

lemma measurable_toll (hW : Measurable W) (j) : Measurable (toll W j) :=
  measurable_const.min (measurable_const.mul hW)

omit [MeasurableSpace Ω] in
lemma bounded_toll (h : ∀ x, 0 ≤ W x) (j : ℕ) (x : Ω) : ‖toll W j x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ toll W j x from
    le_min zero_le_one (mul_nonneg (by positivity) (h x)))]
  exact min_le_left _ _

lemma small_toll (hW : Measurable W) (h : ∀ x, 0 ≤ W x) :
    Tendsto (fun j ↦ ∫ x, toll W j x ∂μ) atTop (𝓝 0) := by
  have he : (∫ _ : Ω, (0:ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun j ↦
    (measurable_toll hW j).aestronglyMeasurable) (integrable_const _)
    (fun j ↦ ae_of_all _ (bounded_toll h j)) (ae_of_all _ fun x ↦ ?_)
  simpa only [zero_mul,min_eq_right zero_le_one] using
    (tendsto_const_nhds (x := (1:ℝ))).min
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (W x))

end Mean

section Cesaro

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} {W : Ω → ℝ} {q ε : ℝ}

/-- A different small scalar may be selected for each horizon and initial
point. Large endpoint values affect a vanishing fraction of the sum. -/
theorem attenuate (ht : Ergodic T μ) (hW : Measurable W) (h : ∀ x, 0 ≤ W x)
    (hq : 0 ≤ q) (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) →
      ∀ᶠ n in atTop, (∑ i ∈ Finset.range (Wagers.size q n),
        min 1 (a n * W (T^[i] x))) ≤ ε*n := by
  have hlim := (small_toll (μ := μ) hW h).const_mul q
  rw [mul_zero] at hlim
  obtain ⟨j,hj⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hi : Integrable (toll W j) μ :=
    (integrable_const (1:ℝ)).mono' (measurable_toll hW j).aestronglyMeasurable
      (ae_of_all _ (bounded_toll h j))
  filter_upwards [Likelihood.limit ht (measurable_toll hW j) hi] with x hx
  intro a ha
  have hed := Wagers.rescale (f := fun n ↦ Likelihood.score T (toll W j) n x) hq hx
  filter_upwards [hed.eventually (gt_mem_nhds hj),eventually_gt_atTop 0,
    ha.eventually (ge_mem_nhds (by positivity : 0 < 1/((j:ℝ)+1)))] with n hn hn' h₀
  refine le_trans ?_ ((div_lt_iff₀ (by exact_mod_cast hn' : (0:ℝ) < n)).mp hn).le
  exact Finset.sum_le_sum fun _ _ ↦ min_le_min le_rfl
    (mul_le_mul_of_nonneg_right h₀ (h _))

end Cesaro

end Nested
end
