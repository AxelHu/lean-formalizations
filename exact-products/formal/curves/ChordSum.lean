import ShortChords
import HitMoments

/-! Pay once for each dyadic range of parameter separations. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


def traceHit (g : Screen) (p : ℝ × ℝ) :=
  g.f (p.2-p.1) (p.2^2-p.1^2)

def band (r : ℝ) := {p | gap p ≤ r}

variable (g : Screen)

theorem trace_int : Integrable (traceHit g) times :=
  bounded (g.eval (continuous_snd.sub continuous_fst).measurable (by fun_prop))
    (fun _ => g.pos _ _) (fun _ => g.le _ _)

theorem trunc_int (r : ℝ) : Integrable ((band r).indicator (traceHit g)) times :=
  (trace_int g).indicator (measurableSet_le gap_meas measurable_const)

def trunc (g : Screen) (r : ℝ) := ∫ p, (band r).indicator (traceHit g) p ∂times

theorem trunc_le {r : ℝ} (hr : 0 ≤ r) : trunc g r ≤ 4*r := by
  have mb : MeasurableSet (band r) := measurableSet_le gap_meas measurable_const
  unfold trunc
  rw [integral_prod _ (trunc_int g r)]
  have hs (s : ℝ) : (∫ t, (band r).indicator (traceHit g) (s,t) ∂clock) ≤ 2*r := by
    let S := Icc (s-r) (s+r)
    have i : Integrable (fun t => (band r).indicator (traceHit g) (s,t)) clock := by
      refine bounded (((g.eval (continuous_snd.sub continuous_fst).measurable
        (by fun_prop)).indicator mb).comp measurable_prodMk_left) ?_ (C := 1) ?_
      · exact fun t => indicator_nonneg (fun _ _ => g.pos _ _) _
      · exact fun t => (indicator_le_self' (fun _ _ => g.pos _ _) _).trans (g.le _ _)
    calc
      _ ≤ ∫ t, S.indicator (fun _ => (1:ℝ)) t ∂clock := by
        refine integral_mono i ((integrable_const (1:ℝ)).indicator measurableSet_Icc) ?_
        intro t
        change (band r).indicator (traceHit g) (s,t) ≤ S.indicator (fun _ => (1:ℝ)) t
        by_cases st : (s,t) ∈ band r
        · have near : |t-s| ≤ r := st
          have mem : t ∈ S := by
            obtain ⟨l,h⟩ := abs_le.mp near
            constructor <;> linarith
          rw [indicator_of_mem st,indicator_of_mem mem]
          exact g.le _ _
        rw [indicator_of_notMem st]
        exact indicator_nonneg (fun _ _ => zero_le_one) _
      _ ≤ _ := by
        rw [integral_indicator_const _ (show MeasurableSet S from measurableSet_Icc),
          smul_eq_mul,mul_one]
        unfold clock S
        rw [measureReal_restrict_apply measurableSet_Icc]
        apply (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne).trans
        rw [volume_real_Icc,max_eq_left (by linarith)]
        linarith
  refine (integral_mono (trunc_int g r).integral_prod_left (integrable_const (2*r)) hs).trans_eq ?_
  unfold clock time
  rw [setIntegral_const,smul_eq_mul,volume_real_Icc]
  norm_num
  ring

theorem time_pairs : ∀ᵐ p ∂times, p ∈ time ×ˢ time := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨hs,ht⟩

theorem trunc_double {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (h : g.Thin u) :
    trunc g (2*r) ≤ trunc g r + 8*u := by
  let f := Function.uncurry (weight (g.clip r))
  have i : Integrable f times := weight_int _
  have e : (∫ p, f p ∂times) ≤ 8*r*u := by
    rw [integral_prod _ i]
    refine (weighted_chord (g.clip r)).trans ?_
    linarith [clip_area g r hr.le hu h]
  have le : ∀ᵐ p ∂times,
      r * (band (2*r)).indicator (traceHit g) p ≤
        r * (band r).indicator (traceHit g) p + f p := by
    filter_upwards [time_pairs] with p hp
    have fp : 0 ≤ f p := mul_nonneg (abs_nonneg _) ((g.clip r).pos _ _)
    by_cases a : p ∈ band r
    · have b : p ∈ band (2*r) := (show gap p ≤ r from a).trans (by linarith)
      rw [indicator_of_mem a,indicator_of_mem b]
      exact le_add_of_nonneg_right fp
    rw [indicator_of_notMem a,mul_zero,zero_add]
    by_cases b : p ∈ band (2*r)
    · rw [indicator_of_mem b]
      change r * traceHit g p ≤ |p.2-p.1| * (g.clip r).f (p.2-p.1) (p.2^2-p.1^2)
      rw [clip_eq g r hp.1 hp.2 b]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge a) (g.pos _ _)
    rw [indicator_of_notMem b,mul_zero]
    exact fp
  have z := integral_mono_ae ((trunc_int g (2*r)).const_mul r)
    (((trunc_int g r).const_mul r).add i) le
  simp only [Pi.add_apply,integral_add ((trunc_int g r).const_mul r) i,integral_const_mul] at z
  apply le_of_mul_le_mul_left _ hr
  unfold trunc
  linarith

theorem dyadic_chord {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (h : g.Thin u)
    (n : ℕ) (big : 2 ≤ 2^n*r) :
    (∫ p, traceHit g p ∂times) ≤ 4*r+8*n*u := by
  have e (k : ℕ) : trunc g (2^k*r) ≤ 4*r+8*k*u := by
    induction k with
    | zero => simpa using trunc_le g hr.le
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      refine (trunc_double g (by positivity) hu h).trans ?_
      push_cast
      linarith
  refine le_trans (le_of_eq ?_) (e n)
  unfold trunc
  apply integral_congr_ae
  filter_upwards [time_pairs] with p hp
  have a : |p.2-p.1| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith [hp.1.1,hp.1.2,hp.2.1,hp.2.2])
  exact (indicator_of_mem (show p ∈ band (2^n*r) from a.trans big) _).symm

end FlagRecovery.Curve
