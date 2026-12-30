import PixelLog

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! The logarithmic parameter of the affine problem visits exactly
the interval [1/2,2], with derivative bounded above and below. -/

theorem scale_covers : Icc (1/2:ℝ) 2 ⊆ scale '' logTime := by
  have c : Continuous scale := by unfold scale; fun_prop (disch := norm_num)
  have r := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) c.continuousOn
  simpa only [scale,rpow_neg_one,rpow_one,one_div] using r

theorem scale_lower (A : Set ℝ) (h : MeasurableSet A) (sub : A ⊆ Icc (1/2:ℝ) 2) :
    clock.real A ≤ 2 * (volume.restrict logTime).real (scale ⁻¹' A) := by
  let f := fun (x:ℝ) => Real.log 2 * (2:ℝ)^x
  have hd (x : ℝ) (_ : x ∈ logTime) : HasDerivWithinAt scale (f x) logTime x := by
    apply HasDerivAt.hasDerivWithinAt
    simpa only [scale,f,mul_one] using
      HasDerivAt.const_rpow (by norm_num : (0:ℝ) < 2) (hasDerivAt_id' x)
  have m : StrictMono scale :=
    fun _ _ ht => Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) ht
  have sub1 : scale '' logTime ⊆ time := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Real.rpow_nonneg (by norm_num) x,(m.monotone hx.2).trans
      (by unfold scale;rw [Real.rpow_one])⟩
  have df (x) (hx : x ∈ logTime) : |f x| ≤ 2 := by
    have a : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have b : (2:ℝ)^x ≤ 2 := (m.monotone hx.2).trans (by unfold scale;rw [Real.rpow_one])
    have v : 0 ≤ (2:ℝ)^x := Real.rpow_nonneg (by norm_num) _
    have u : 0 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    unfold f
    rw [abs_of_nonneg (mul_nonneg u v)]
    exact (mul_le_of_le_one_left v a).trans b
  let g := A.indicator (fun _ => (1:ℝ))
  have ig : IntegrableOn g time volume := (integrable_const _).indicator h
  have mi : MeasurableSet (scale ⁻¹' A) :=
    (show Continuous scale by unfold scale; fun_prop (disch := norm_num)).measurable h
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Icc hd m.injective.injOn g).mp (ig.mono_set sub1)
  have sa := sub.trans scale_covers
  calc
    _ = ∫ x in scale '' logTime, g x := by
      unfold g
      rw [integral_indicator_const _ h,smul_eq_mul,mul_one,clock,
        measureReal_restrict_apply h,inter_eq_self_of_subset_left (sa.trans sub1),
        measureReal_restrict_apply h,inter_eq_self_of_subset_left sa]
    _ = ∫ x in logTime, |f x| • g (scale x) := by
      rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd m.injective.injOn g]
    _ ≤ ∫ x in logTime, 2 * (scale ⁻¹' A).indicator (fun _ => (1:ℝ)) x := by
      have ic : Integrable ((scale ⁻¹' A).indicator (fun _ => (1:ℝ)))
          (volume.restrict logTime) := (integrable_const (1:ℝ)).indicator mi
      refine setIntegral_mono_on hi (ic.const_mul 2) measurableSet_Icc ?_
      intro x hx
      by_cases mem : scale x ∈ A
      · rw [indicator_of_mem (show x ∈ scale ⁻¹' A from mem),show g (scale x) = 1 from
          indicator_of_mem mem _,smul_eq_mul,mul_one,mul_one]
        exact df x hx
      · rw [indicator_of_notMem (show x ∉ scale ⁻¹' A from mem),
          show g (scale x) = 0 from indicator_of_notMem mem _,smul_zero,mul_zero]
    _ = _ := by rw [integral_const_mul,integral_indicator_const _ mi,smul_eq_mul,mul_one]

def logDuration (n : ℕ) (P T : Finset Pixel) :=
  ∑ p ∈ P, (volume.restrict logTime).real (scale ⁻¹' accepts n T p)

theorem compare_clocks (n : ℕ) (P T : Finset Pixel) :
    duration n P T ≤ 2 * logDuration n P T ∧ logDuration n P T ≤ 4 * duration n P T := by
  unfold duration logDuration
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun p _ => scale_lower _ (accepts_meas n T p) (fun _ h => h.1),
    Finset.sum_le_sum fun p _ => scale_bound _ (accepts_meas n T p)⟩

theorem optimal_log_clock {n : ℕ} (h : 3 ≤ n) :
    (∀ P T : Finset Pixel, Separated T → T ⊆ P →
      logDuration n P T ≤ 48 * rate n * P.card) ∧
    (∃ P T : Finset Pixel, P.Nonempty ∧ Separated T ∧ T ⊆ P ∧
      rate n * P.card ≤ 36352 * logDuration n P T) := by
  obtain ⟨upper,P,T,ne,g,sub,low⟩ := optimal_rate h
  constructor
  · intro U S a b
    linarith only [(compare_clocks n U S).2,upper U S a b]
  · exact ⟨P,T,ne,g,sub,by linarith only [(compare_clocks n P T).1,low]⟩

end FlagRecovery.Curve.Grid
