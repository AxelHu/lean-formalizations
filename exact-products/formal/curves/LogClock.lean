import CurveHits
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Passing to the base-two logarithmic parameter on [-1,1]. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


def scale (w : ℝ) := (2:ℝ)^w

abbrev logTime := Icc (-1:ℝ) 1

theorem scale_bound (A : Set ℝ) (h : MeasurableSet A) :
    (volume.restrict logTime).real (scale ⁻¹' A) ≤ 4 * clock.real A := by
  let f := fun (x:ℝ) => Real.log 2 * (2:ℝ)^x
  have hd (x : ℝ) (_ : x ∈ logTime) : HasDerivWithinAt scale (f x) logTime x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [scale,f,mul_one] using
      HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 2) (hasDerivAt_id' x)
  have m : StrictMono scale :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) ht
  have sub : scale '' logTime ⊆ time := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Real.rpow_nonneg (by norm_num) x,(m.monotone hx.2).trans
      (by unfold scale;rw [Real.rpow_one])⟩
  have df (x) (hx : x ∈ logTime) : 1 ≤ 4*|f x| := by
    have b : 1/2 ≤ (2:ℝ)^x := by
      apply le_trans _ (m.monotone hx.1)
      unfold scale
      rw [rpow_neg_one,one_div]
    have a : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    unfold f
    linarith [mul_le_mul a b (by norm_num) (by linarith), le_abs_self (Real.log 2 * (2:ℝ)^x)]
  let g := A.indicator (fun _ => (1:ℝ))
  have ig : IntegrableOn g time volume := (integrable_const _).indicator h
  have mi : MeasurableSet (scale ⁻¹' A) :=
    (show Continuous scale by unfold scale; fun_prop (disch := norm_num)).measurable h
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Icc hd m.injective.injOn g).mp (ig.mono_set sub)
  calc
    _ = ∫ x in logTime, (scale ⁻¹' A).indicator (fun _ => (1:ℝ)) x := by
      rw [integral_indicator_const _ mi,smul_eq_mul,mul_one]
    _ ≤ ∫ x in logTime, 4 * (|f x| • g (scale x)) := by
      have ic : Integrable ((scale ⁻¹' A).indicator (fun _ => (1:ℝ)))
          (volume.restrict logTime) := (integrable_const (1:ℝ)).indicator mi
      refine setIntegral_mono_on ic (hi.const_mul 4) measurableSet_Icc ?_
      intro x hx
      by_cases mem : scale x ∈ A
      · rw [indicator_of_mem (show x ∈ scale ⁻¹' A from mem),show g (scale x) = 1 from
          indicator_of_mem mem _,smul_eq_mul,mul_one]
        exact df x hx
      · rw [indicator_of_notMem (show x ∉ scale ⁻¹' A from mem),
          show g (scale x) = 0 from indicator_of_notMem mem _,smul_zero,mul_zero]
    _ = 4 * ∫ x in scale '' logTime, g x := by
      rw [integral_const_mul,integral_image_eq_integral_abs_deriv_smul
        measurableSet_Icc hd m.injective.injOn g]
    _ ≤ 4 * ∫ x, g x ∂clock := mul_le_mul_of_nonneg_left (setIntegral_mono_set ig
      (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
      (Eventually.of_forall fun _ => @sub _)) (by norm_num)
    _ = _ := by unfold g; rw [integral_indicator_const _ h,smul_eq_mul,mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def radial (E : Set (Ω × ℝ)) :=
  ∫ x, (volume.restrict logTime).real (scale ⁻¹' active E x) ∂μ

theorem radial_bound {E : Set (Ω × ℝ)} (h : MeasurableSet E) :
    radial μ E ≤ 4 * length μ E := by
  have c : Continuous scale := by unfold scale; fun_prop (disch := norm_num)
  have m : MeasurableSet ((fun a : Ω × ℝ => (a.1,scale a.2)) ⁻¹' E) :=
    (measurable_fst.prodMk (c.measurable.comp measurable_snd)) h
  have i := bounded (μ := μ)
    (measurable_measure_prodMk_left (ν := volume.restrict logTime) m).ennreal_toReal
    (fun _ => measureReal_nonneg) (fun _ => measureReal_mono (subset_univ _))
  have j := bounded (μ := μ)
    (measurable_measure_prodMk_left (ν := clock) h).ennreal_toReal
    (fun _ => measureReal_nonneg) (fun _ => measureReal_mono (subset_univ _))
  unfold length
  rw [← integral_const_mul]
  exact integral_mono i (j.const_mul _) fun _ => scale_bound _ (measurable_prodMk_left h)

end FlagRecovery.Curve
