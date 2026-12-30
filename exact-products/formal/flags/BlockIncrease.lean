import ClippedSquare
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! A fixed block of a martingale with conditional variance bounded below.
The assertion needs no independence of successive increments. -/

noncomputable section
namespace FlagRecovery.Occupation
open MeasureTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R v C : ℝ} {X Z : Ω → ℝ}

omit m₀ in
theorem mclip (R : ℝ) (h : Measurable[m] X) :
    Measurable[m] (fun x => clip R (X x)) :=
  measurable_const.max (measurable_const.min h)

omit [IsFiniteMeasure μ] in
theorem icost (pos : 0 ≤ R) (h : Measurable X) (i : Integrable X μ) :
    Integrable (fun x => cost R (X x)) μ := by
  have a := mclip R h
  have b : Measurable (fun x => cost R (X x)) :=
    (((measurable_const.mul h).mul a).sub (a.pow_const _))
  refine (i.abs.const_mul (4*R)).mono' b.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (positive pos (X x))]
  exact linear pos (X x)

omit m₀ in
theorem band_measurable (R : ℝ) (h : Measurable[m] X) :
    MeasurableSet[m] {x | |X x| ≤ R} := by
  letI : MeasurableSpace Ω := m
  simpa only [Real.norm_eq_abs] using
    (measurableSet_le h.norm (measurable_const (a := R)))

theorem mean_zero (hm : m ≤ m₀) (f g : Ω → ℝ)
    (h : Measurable[m] f) (ig : Integrable g μ) (i : Integrable (f*g) μ)
    (mart : μ[g | m] =ᵐ[μ] 0) : ∫ x, f x * g x ∂μ = 0 := by
  change (∫ x, (f*g) x ∂μ) = _
  rw [← integral_condExp hm]
  have t := condExp_mul_of_stronglyMeasurable_left h.stronglyMeasurable i ig
  have e : μ[f*g | m] =ᵐ[μ] 0 := by
    filter_upwards [t,mart] with x hx he
    simp [hx,he]
  rw [integral_congr_ae e]
  simp

theorem increase (hm : m ≤ m₀) (pos : 0 < R) (large : 2*C ≤ v * R^2)
    (hx : Measurable[m] X) (hz : Measurable Z)
    (ix : Integrable X μ) (iz : Integrable Z μ)
    (mart : μ[Z-X | m] =ᵐ[μ] 0)
    (i₂ : Integrable (fun x => (Z x-X x)^2) μ)
    (i₄ : Integrable (fun x => (Z x-X x)^4) μ)
    (lo : (fun _ => v) ≤ᵐ[μ] μ[fun x => (Z x-X x)^2 | m])
    (hi : μ[fun x => (Z x-X x)^4 | m] ≤ᵐ[μ] (fun _ => C)) :
    v/2 * μ.real {x | |X x| ≤ R} ≤
      (∫ x, cost R (Z x) ∂μ) - ∫ x, cost R (X x) ∂μ := by
  let A := {x | |X x| ≤ R}
  have hA : MeasurableSet[m] A := band_measurable R hx
  have ha : MeasurableSet A := hm A hA
  let f := fun x => 2 * clip R (X x)
  have mf : Measurable[m] f := measurable_const.mul (mclip R hx)
  have ib : Integrable (f * (Z-X)) μ := by
    refine (iz.sub ix).bdd_mul (c := 4*R)
      (mf.mono hm le_rfl).aestronglyMeasurable ?_
    filter_upwards with x
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [clipped pos.le (X x)]
  have zero := mean_zero hm f (Z-X) mf (iz.sub ix) ib mart
  have ax := icost pos.le (hx.mono hm le_rfl) ix
  have az := icost pos.le hz iz
  have comp := integral_mono (((i₂.const_mul (R^2)).sub i₄).indicator ha)
    (((az.sub ax).sub ib).const_mul (R^2)) (by
      intro x
      simp only [Pi.sub_apply, Pi.mul_apply, f]
      by_cases h : x ∈ A
      · rw [indicator_of_mem h]
        simpa using jump pos.le h (Z x-X x)
      · rw [indicator_of_notMem h]
        have t := tangent pos.le (X x) (Z x-X x)
        rw [add_sub_cancel] at t
        exact mul_nonneg (sq_nonneg R) t)
  simp only [integral_indicator ha, Pi.sub_apply, Pi.mul_apply] at comp
  erw [integral_sub (i₂.const_mul (R^2)).integrableOn i₄.integrableOn,
      integral_const_mul, integral_const_mul,
      integral_sub (az.sub ax) ib, integral_sub az ax] at comp
  simp only [Pi.sub_apply] at zero
  erw [zero,sub_zero] at comp
  have l₂ : v * μ.real A ≤ ∫ x in A, (Z x-X x)^2 ∂μ := by
    rw [← setIntegral_condExp hm i₂ hA]
    have b := integral_mono_ae (integrable_const v)
      (integrable_condExp.integrableOn (s := A)) (ae_restrict_of_ae lo)
    simpa [mul_comm] using b
  have u₄ : (∫ x in A, (Z x-X x)^4 ∂μ) ≤ C * μ.real A := by
    rw [← setIntegral_condExp hm i₄ hA]
    have b := integral_mono_ae (integrable_condExp.integrableOn (s := A))
      (integrable_const C) (ae_restrict_of_ae hi)
    simpa [mul_comm] using b
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  refine le_trans ?_ comp
  change R^2 * (v/2 * μ.real A) ≤ _
  linarith only [mul_le_mul_of_nonneg_left l₂ (sq_nonneg R),u₄,
    mul_le_mul_of_nonneg_right large (measureReal_nonneg (μ := μ) (s := A))]

end FlagRecovery.Occupation
