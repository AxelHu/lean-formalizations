import Taper

/-! Factorization for two independent observations. The functions are
phases in radians and require only measurability. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Filter Function

variable {A S Q : Type*} [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Q]
  {μ : Measure S} {ν : Measure Q} {ρ : Measure A}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

theorem square_meas {φ : A → S → ℝ} (h : Measurable (uncurry φ)) :
    Measurable (fun a => square μ (φ a)) := by
  have i : Measurable (fun a => ∫ x, cos (φ a x) ∂μ) :=
    h.cos.stronglyMeasurable.integral_prod_right'.measurable
  have j : Measurable (fun a => ∫ x, sin (φ a x) ∂μ) :=
    h.sin.stronglyMeasurable.integral_prod_right'.measurable
  exact (i.pow_const 2).add (j.pow_const 2)

theorem square_bound {f : S → ℝ} (h : Measurable f) :
    square μ f ≤ μ.real univ * μ.real univ := by
  rw [square_eq h]
  have i := int_cosine (μ := μ.prod μ)
    ((h.comp measurable_fst).sub (h.comp measurable_snd))
  have a := integral_mono i (integrable_const (1 : ℝ)) (fun _ => cos_le_one _)
  rw [integral_const, smul_eq_mul, mul_one, ← univ_prod_univ, measureReal_prod_prod] at a
  exact a

theorem square_int {φ : A → S → ℝ} (h : Measurable (uncurry φ)) :
    Integrable (fun a => square μ (φ a)) ρ := by
  refine Integrable.of_bound (square_meas h).aestronglyMeasurable
    (μ.real univ * μ.real univ) ?_
  filter_upwards with a
  rw [norm_eq_abs, abs_of_nonneg (square_nonneg _)]
  exact square_bound (h.comp (measurable_const.prodMk measurable_id))

theorem trig_int {f : S → ℝ} {g : Q → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ y, |g y| ≤ 1) :
    Integrable (fun z : S × Q => f z.1 * g z.2) (μ.prod ν) := by
  refine Integrable.of_bound ((hf.comp measurable_fst).mul
    (hg.comp measurable_snd)).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [norm_eq_abs, abs_mul]
  exact mul_le_one₀ (bf _) (abs_nonneg _) (bg _)

theorem convolution {f : S → ℝ} {g : Q → ℝ} (hf : Measurable f) (hg : Measurable g) :
    square (μ.prod ν) (fun z => f z.1 + g z.2) = square μ f * square ν g := by
  have cc := trig_int (μ := μ) (ν := ν) hf.cos hg.cos
    (fun _ => abs_cos_le_one _) (fun _ => abs_cos_le_one _)
  have ss := trig_int (μ := μ) (ν := ν) hf.sin hg.sin
    (fun _ => abs_sin_le_one _) (fun _ => abs_sin_le_one _)
  have sc := trig_int (μ := μ) (ν := ν) hf.sin hg.cos
    (fun _ => abs_sin_le_one _) (fun _ => abs_cos_le_one _)
  have cs := trig_int (μ := μ) (ν := ν) hf.cos hg.sin
    (fun _ => abs_cos_le_one _) (fun _ => abs_sin_le_one _)
  simp only [square, cos_add, sin_add]
  rw [integral_sub cc ss, integral_add sc cs,
      integral_prod_mul (fun x => cos (f x)) (fun y => cos (g y)),
      integral_prod_mul (fun x => sin (f x)) (fun y => sin (g y)),
      integral_prod_mul (fun x => sin (f x)) (fun y => cos (g y)),
      integral_prod_mul (fun x => cos (f x)) (fun y => sin (g y))]
  ring

def phase (X Y : S → ℝ) (u v : Sample) (x : S) : ℝ :=
  freq u * X x + freq v * Y x

theorem phase_meas {X Y : S → ℝ} (h : Measurable X) (g : Measurable Y) :
    Measurable (uncurry (fun w : Sample × Sample => phase X Y w.1 w.2)) :=
  ((freq_meas.comp (measurable_fst.comp measurable_fst)).mul (h.comp measurable_snd)).add
    ((freq_meas.comp (measurable_snd.comp measurable_fst)).mul (g.comp measurable_snd))

omit [MeasurableSpace S] in
theorem two_kernel {X Y : S → ℝ} (x y : S) :
    kernel (samples.prod samples)
        (fun w : Sample × Sample => phase X Y w.1 w.2) x y =
      taper (X x - X y) * taper (Y x - Y y) := by
  have meas : Measurable (fun w : Sample × Sample =>
      phase X Y w.1 w.2 x - phase X Y w.1 w.2 y) := by
    unfold phase
    have i : Measurable (fun w : Sample × Sample => freq w.1) := freq_meas.comp measurable_fst
    have j : Measurable (fun w : Sample × Sample => freq w.2) := freq_meas.comp measurable_snd
    exact ((i.mul_const _).add (j.mul_const _)).sub ((i.mul_const _).add (j.mul_const _))
  rw [kernel, integral_prod_symm _ (int_cosine meas), taper_eq (Y x - Y y),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [← shifted]
  apply integral_congr_ae
  filter_upwards with u
  dsimp only [phase]
  congr 1
  ring

end FlagRecovery.Energy
