import CurveArea

/-! For a set of times of length a, the integral of |t-s| over
ordered pairs of these times is at least a³/8. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


def gap (p : ℝ × ℝ) := |p.2-p.1|

theorem gap_meas : Measurable gap := (continuous_snd.sub continuous_fst).abs.measurable

theorem gap_int : Integrable gap (clock.prod clock) := by
  apply rectangle (f := fun s t => |t-s|) measurableSet_Icc measurableSet_Icc
    gap_meas (C := 2)
  intro s hs t ht
  rw [abs_abs]
  exact abs_le.mpr (by constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])

theorem gap_from (s : ℝ) : Integrable (fun t => |t-s|) clock :=
  (show Continuous (fun t : ℝ => |t-s|) by fun_prop).continuousOn.integrableOn_Icc

theorem one_time (A : Set ℝ) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r*(clock.real A) - 2*r^2 ≤ ∫ t in A, |t-s| ∂clock := by
  let R := Icc (s-r) (s+r)
  have near : (clock.restrict A).real R ≤ 2*r := by
    unfold clock R
    rw [measureReal_restrict_apply measurableSet_Icc,
      measureReal_restrict_apply' measurableSet_Icc]
    refine (measureReal_mono (inter_subset_left.trans inter_subset_left)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).trans ?_
    rw [Real.volume_real_Icc, max_le_iff]
    constructor <;> linarith
  let cut := R.indicator (fun _ : ℝ => r)
  have ic : Integrable cut (clock.restrict A) :=
    (integrable_const r).indicator measurableSet_Icc
  have estimate : ∀ t : ℝ, r ≤ |t-s| + cut t := by
    intro t
    by_cases tR : t ∈ R
    · rw [show cut t = r from indicator_of_mem tR _]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [show cut t = 0 from indicator_of_notMem tR _,add_zero]
      by_contra! lt
      obtain ⟨l,h⟩ := abs_lt.mp lt
      apply tR
      constructor <;> linarith
  have i : Integrable (fun t => |t-s|) (clock.restrict A) := (gap_from s).integrableOn
  have h := integral_mono (integrable_const r) (i.add ic) estimate
  simp only [Pi.add_apply] at h
  rw [integral_add i ic,setIntegral_const,smul_eq_mul] at h
  unfold cut at h
  rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right near hr]

theorem pair_lower (A : Set ℝ) :
    clock.real A ^ 3 ≤
      8 * ∫ p in A ×ˢ A, gap p ∂clock.prod clock := by
  have h : Integrable gap ((clock.restrict A).prod (clock.restrict A)) := by
    rw [Measure.prod_restrict]
    exact gap_int.integrableOn
  rw [← Measure.prod_restrict,integral_prod _ h]
  have b := integral_mono
    (integrable_const (clock.real A/4*clock.real A - 2*(clock.real A/4)^2))
    h.integral_prod_left (fun s => one_time A s (by positivity : 0 ≤ clock.real A/4))
  rw [setIntegral_const,smul_eq_mul] at b
  unfold gap at b ⊢
  linarith

end FlagRecovery.Curve
