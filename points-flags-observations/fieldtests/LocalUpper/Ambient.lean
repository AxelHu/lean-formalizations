import LocalUpper.Radii
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! # Upper local dimension via differentiation of volume -/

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

section Density

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {ν : Measure E} [ν.IsAddHaarMeasure] {x : E} {u : ℝ}

theorem compare_haar (ν μ : Measure E) [ν.IsAddHaarMeasure] [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ν (ball x (r/2)) ≤ C * μ (ball x r) := by
  have hc : Tendsto (fun r : ℝ ↦ r/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show ContinuousWithinAt (fun r : ℝ ↦ r/2) (Ioi 0) 0 by fun_prop).tendsto
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    exact (half_pos hr : 0 < r/2)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ,ν.rnDeriv_lt_top μ] with x hx ht
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht.ne
  have hf : (n:ℝ≥0∞) ≠ ∞ := by simp
  refine ⟨n,ne_of_gt ((zero_le _).trans_lt hn),hf,?_⟩
  filter_upwards [self_mem_nhdsWithin,(hx.comp hc).eventually (gt_mem_nhds hn)] with r hr hv
  change 0 < r at hr
  change ν (closedBall x (r/2)) / μ (closedBall x (r/2)) < n at hv
  have hh : μ (closedBall x (r/2)) ≠ 0 := by
    intro h
    have hp : ν (closedBall x (r/2)) ≠ 0 :=
      (ν.measure_pos_of_mem_nhds (closedBall_mem_nhds _ (half_pos hr))).ne'
    rw [h,ENNReal.div_zero hp] at hv
    exact hv.not_ge le_top
  exact (measure_mono ball_subset_closedBall).trans (((ENNReal.div_le_iff hh
    (measure_ne_top _ _)).mp hv.le).trans (mul_le_mul_right
      (measure_mono (closedBall_subset_ball (half_lt_self hr))) _))

end Density

section Ambient

open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {ν : Measure E} [ν.IsAddHaarMeasure] {x : E} {u : ℝ}

theorem haar_payment (ν : Measure E) [ν.IsAddHaarMeasure] (x : E)
    {C : ℝ≥0∞} (hc : C ≠ ∞) (hu : (finrank ℝ E:ℝ) < u) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), C * ENNReal.ofReal (r^u) ≤ ν (ball x (r/2)) := by
  let k := finrank ℝ E
  have hδ : 0 < u-k := sub_pos.mpr hu
  have he : Tendsto (fun r : ℝ ↦ r^(u-k)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hδ.ne'] using
      ((Real.continuous_rpow_const hδ.le).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have ht := ENNReal.Tendsto.const_mul (a := C) (ENNReal.tendsto_ofReal he) (Or.inr hc)
  rw [ENNReal.ofReal_zero,mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,
    ht.eventually (gt_mem_nhds (measure_ball_pos ν (0:E) (by norm_num : 0 < (1/2:ℝ))))]
    with r hr hv
  change 0 < r at hr
  have h : r^u = r^k * r^(u-k) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr,show (k:ℝ) + (u-k) = u by ring]
  rw [h,ENNReal.ofReal_mul (by positivity),mul_left_comm]
  refine (mul_le_mul_right hv.le (ENNReal.ofReal (r^k))).trans_eq ?_
  rw [ν.addHaar_ball_of_pos 0 (by norm_num : 0 < (1/2:ℝ)),
    ν.addHaar_ball_of_pos x (half_pos hr),← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← mul_pow,mul_one_div]

theorem ambient (μ : Measure E) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, LocalUpper.Upper μ id (finrank ℝ E) x := by
  let ν := Measure.addHaar (G := E)
  filter_upwards [compare_haar ν μ] with x hx
  obtain ⟨C,hC,hf,h⟩ := hx
  intro u hu
  filter_upwards [haar_payment ν x hf hu,h] with r hr hr'
  exact (ENNReal.mul_le_mul_iff_right hC hf).mp (hr.trans hr')

end Ambient

end LocalUpper
end
