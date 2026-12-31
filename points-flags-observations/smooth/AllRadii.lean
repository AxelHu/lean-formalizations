import AllDepths
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

open Metric

theorem radius_limits {I F : ℝ → ℝ} {scale l u : ℝ} (hp : 0 < scale)
    (hI : Monotone I) (hF : ∀ t : ℝ, F (Real.exp (-(scale*t))) = I t / t)
    (he : Endpoints (fun n => I n / n) l u) :
    liminf F (𝓝[>] 0) = l ∧ limsup F (𝓝[>] 0) = u := by
  have hs : Tendsto (fun n : ℕ => Real.exp (-(scale * n))) atTop (𝓝[>] 0) :=
    Real.tendsto_exp_atBot_nhdsGT.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hp))
  have ht : Tendsto (fun r : ℝ => -Real.log r / scale) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hp
  have hb (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), l - ε ≤ F r ∧ F r ≤ u + ε := by
    filter_upwards [ht.eventually (between_levels hI he hε), self_mem_nhdsWithin] with r hr hr'
    have h := hF (-Real.log r / scale)
    rw [mul_div_cancel₀ _ hp.ne', neg_neg, Real.exp_log (show 0 < r from hr')] at h
    rwa [h]
  have hlo := isBoundedUnder_of_eventually_ge ((hb 1 one_pos).mono fun _ t => t.1)
  have hhi := isBoundedUnder_of_eventually_le ((hb 1 one_pos).mono fun _ t => t.2)
  constructor
  · apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      refine liminf_le_of_frequently_le (hs.frequently ?_) hlo
      exact (he.down ε hε).mono fun n hn => (hF n).trans_le hn
    · exact le_of_forall_pos_sub_le fun ε hε =>
        le_liminf_of_le hhi.isCoboundedUnder_ge ((hb ε hε).mono fun _ t => t.1)
  · apply le_antisymm
    · exact le_of_forall_pos_le_add fun ε hε =>
        limsup_le_of_le hlo.isCoboundedUnder_le ((hb ε hε).mono fun _ t => t.2)
    · apply le_of_forall_pos_sub_le
      intro ε hε
      refine le_limsup_of_frequently_le (hs.frequently ?_) hhi
      exact (he.up ε hε).mono fun n hn => hn.trans_eq (hF n).symm

variable {Y : Type} [PseudoMetricSpace Y] [MeasurableSpace Y]

def localRatio (ν : Measure Y) (y : Y) (r : ℝ) : ℝ :=
  Real.log (ν.real (ball y r)) / Real.log r

def HasPair (ν : Measure Y) (y : Y) (l u : ℝ) : Prop :=
  liminf (localRatio ν y) (𝓝[>] 0) = l ∧ limsup (localRatio ν y) (𝓝[>] 0) = u

theorem continuous_radii {ν : Measure Y} [IsFiniteMeasure ν] {y : Y} (hy : y ∈ ν.support)
    {scale l u : ℝ} (hp : 0 < scale)
    (he : Endpoints (fun n : ℕ => -Real.log (ν.real (ball y (Real.exp (-(scale*n))))) / n)
      l u) : HasPair ν y (l/scale) (u/scale) := by
  let I (t : ℝ) := -Real.log (ν.real (ball y (Real.exp (-(scale*t))))) / scale
  have hI : Monotone I := by
    intro s t hst
    have heq := (Measure.mem_support_iff_forall y).mp hy _ (ball_mem_nhds y
      (Real.exp_pos (-(scale*t))))
    have hx : 0 < ν.real (ball y (Real.exp (-(scale*t)))) :=
      ENNReal.toReal_pos heq.ne' (measure_ne_top _ _)
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hx
      (measureReal_mono (ball_subset_ball
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hst hp.le))))))) hp.le
  have hF (t : ℝ) : localRatio ν y (Real.exp (-(scale*t))) = I t / t := by
    unfold localRatio I
    rw [Real.log_exp]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_neg]
    ring
  have h₁ : Endpoints (fun n : ℕ => I n / n) (l/scale) (u/scale) := by
    have he' : Endpoints (fun n : ℕ => I n / n) (0+(1/scale)*l) (0+(1/scale)*u) := by
      apply he.translate (by positivity)
      convert (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))) using 1
      funext n
      unfold I
      simp only [div_eq_mul_inv]
      ring
    simpa only [one_div,zero_add,inv_mul_eq_div] using he'
  exact radius_limits hp hI hF h₁

end FlagRecovery.Smooth
