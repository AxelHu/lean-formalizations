import Oscillation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
Use a difference of uniforms for each frequency. Its cosine transform
is a nonnegative kernel, bounded below on a unit mesh and summable
over translated unit intervals. Spatial coordinates are measured in
the respective mesh units.
-/

noncomputable section
namespace FlagRecovery.Energy
open Set Real MeasureTheory Function Filter

def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by
    rw [unitLaw, Measure.restrict_apply_univ, volume_Ioc]
    simp

abbrev Sample := ℝ × ℝ
abbrev samples : Measure Sample := unitLaw.prod unitLaw
def freq (u : Sample) : ℝ := u.1 - u.2

theorem freq_meas : Measurable freq :=
  measurable_fst.sub measurable_snd

def taper (t : ℝ) : ℝ := square unitLaw (fun x => x*t)

theorem taper_nonneg (t : ℝ) : 0 ≤ taper t := square_nonneg _

theorem taper_eq (t : ℝ) :
    taper t = ∫ u, cos (freq u * t) ∂samples := by
  rw [taper, square_eq (show Measurable (fun x : ℝ => x*t) from measurable_id.mul_const t)]
  simp only [freq, sub_mul]

theorem taper_meas : Measurable taper := by
  have h : Measurable (fun z : ℝ × Sample => cos (freq z.2 * z.1)) :=
    ((freq_meas.comp measurable_snd).mul measurable_fst).cos
  simp_rw [show taper = fun t => ∫ u, cos (freq u * t) ∂samples from funext taper_eq]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem int_cosine {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {f : S → ℝ} (h : Measurable f) :
    Integrable (fun x => cos (f x)) μ := by
  refine Integrable.of_bound h.cos.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _

theorem taper_le_one (t : ℝ) : taper t ≤ 1 := by
  rw [taper_eq]
  have a := integral_mono (int_cosine (μ := samples) (freq_meas.mul_const t))
    (integrable_const (1 : ℝ)) (fun _ => cos_le_one _)
  simpa only [integral_const, probReal_univ, one_smul] using a

theorem taper_lower {t : ℝ} (ht : |t| ≤ 1) : 1/2 ≤ taper t := by
  have j : ∀ᵐ x ∂unitLaw, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have a : ∀ᵐ u ∂samples, |freq u| ≤ 1 := by
    have j₁ : ∀ᵐ u ∂samples, u.1 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae j
    have j₂ : ∀ᵐ u ∂samples, u.2 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae j
    filter_upwards [j₁, j₂] with u h k
    rw [freq, abs_le]
    exact ⟨by linarith [h.1, k.2], by linarith [h.2, k.1]⟩
  have b : (∫ _u, (1:ℝ)/2 ∂samples) ≤ ∫ u, cos (freq u * t) ∂samples := by
    refine integral_mono_ae (integrable_const _) (int_cosine (freq_meas.mul_const _)) ?_
    filter_upwards [a] with u hu
    have m : |freq u * t| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ hu (abs_nonneg _) ht
    have sqb := pow_le_pow_left₀ (abs_nonneg _) m 2
    rw [sq_abs, one_pow] at sqb
    linarith [Real.one_sub_sq_div_two_le_cos (x := freq u * t)]
  rw [integral_const, probReal_univ, one_smul, ← taper_eq] at b
  exact b

theorem taper_formula {t : ℝ} (ht : t ≠ 0) : taper t * t^2 = 2*(1 - cos t) := by
  have a : (∫ x, cos (x*t) ∂unitLaw) = t⁻¹ * sin t := by
    rw [unitLaw, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_right cos ht, integral_cos]
    simp
  have b : (∫ x, sin (x*t) ∂unitLaw) = t⁻¹ * (1 - cos t) := by
    rw [unitLaw, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_right sin ht, integral_sin]
    simp
  rw [taper, square, a, b]
  field_simp
  nlinarith only [sin_sq_add_cos_sq t]

theorem taper_decay (t : ℝ) : taper t * t^2 ≤ 4 := by
  by_cases h : t = 0
  · simp [h]
  rw [taper_formula h]
  linarith [neg_one_le_cos t]

theorem shifted (t c : ℝ) :
    (∫ u, cos (freq u * t + c) ∂samples) = taper t * cos c := by
  let f (u : Sample) := cos (freq u * t + c)
  let g (u : Sample) := cos (freq u * t + (-c))
  have fi : Integrable f samples := int_cosine ((freq_meas.mul_const _).add_const _)
  have gi : Integrable g samples := int_cosine ((freq_meas.mul_const _).add_const _)
  have eq : (∫ u, g u ∂samples) = ∫ u, f u ∂samples := by
    rw [integral_prod_symm g gi, integral_prod f fi]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [g, f, freq]
    rw [show (y-x)*t + -c = -((x-y)*t+c) by ring, cos_neg]
  have s : (∫ u, f u + g u ∂samples) = 2 * (taper t * cos c) := by
    rw [taper_eq, ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [f,g]
    rw [cos_add, cos_add, sin_neg, cos_neg]
    ring
  rw [integral_add fi gi, eq] at s
  change (∫ u, f u ∂samples) = _
  linarith

end FlagRecovery.Energy
