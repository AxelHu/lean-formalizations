import Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Fourier squares for arbitrary finite Borel or abstract sampling spaces.
The phase includes the factor 2π. The fresh flag measure may itself
include a cutoff of integral strictly less than one. -/

noncomputable section
namespace FlagRecovery.Energy
open Set MeasureTheory Real Function Filter

variable {Q A : Type*} [MeasurableSpace Q] [MeasurableSpace A]
  {ν : Measure Q} [IsFiniteMeasure ν] {ρ : Measure A} [IsFiniteMeasure ρ]

def square (ν : Measure Q) (f : Q → ℝ) : ℝ :=
  (∫ x, cos (f x) ∂ν) ^ 2 + (∫ x, sin (f x) ∂ν) ^ 2

omit [IsFiniteMeasure ν] in
theorem square_nonneg (f : Q → ℝ) : 0 ≤ square ν f :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem int_pair {g : Q → ℝ} (hg : Measurable g) (bound : ∀ x, |g x| ≤ 1) :
    Integrable (fun z : Q × Q => g z.1 * g z.2) (ν.prod ν) := by
  refine Integrable.of_bound ((hg.comp measurable_fst).mul
    (hg.comp measurable_snd)).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_one₀ (bound _) (abs_nonneg _) (bound _)

theorem square_eq {f : Q → ℝ} (hf : Measurable f) :
    square ν f = ∫ z : Q × Q, cos (f z.1 - f z.2) ∂ν.prod ν := by
  simp only [cos_sub]
  rw [integral_add (int_pair hf.cos (fun _ => abs_cos_le_one _))
      (int_pair hf.sin (fun _ => abs_sin_le_one _)),
      integral_prod_mul (fun x => cos (f x)) (fun y => cos (f y)),
      integral_prod_mul (fun x => sin (f x)) (fun y => sin (f y))]
  simp only [square, sq]

def kernel (ρ : Measure A) (φ : A → Q → ℝ) (y x : Q) : ℝ :=
  ∫ a, cos (φ a y - φ a x) ∂ρ

theorem int_cos {φ : A → Q → ℝ} (h : Measurable (uncurry φ)) :
    Integrable (uncurry (fun a (z : Q × Q) => cos (φ a z.1 - φ a z.2)))
      (ρ.prod (ν.prod ν)) := by
  have a : Measurable (fun t : A × Q × Q => φ t.1 t.2.1) :=
    h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have b : Measurable (fun t : A × Q × Q => φ t.1 t.2.2) :=
    h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine Integrable.of_bound (a.sub b).cos.aestronglyMeasurable 1 ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact abs_cos_le_one _

theorem expand {φ : A → Q → ℝ} (h : Measurable (uncurry φ)) :
    (∫ a, square ν (φ a) ∂ρ) = ∫ y, ∫ x, kernel ρ φ y x ∂ν ∂ν := by
  have hv (a : A) : Measurable (φ a) := h.comp (measurable_const.prodMk measurable_id)
  have ex (a : A) := square_eq (ν := ν) (hv a)
  simp_rw [ex]
  rw [integral_integral_swap (int_cos h)]
  exact integral_prod _ (int_cos h).integral_prod_right

theorem kernel_trivial {φ : A → Q → ℝ} (h : Measurable (uncurry φ))
    (y x : Q) : kernel ρ φ y x ≤ ρ.real univ := by
  have hv (x : Q) : Measurable (fun a => φ a x) :=
    h.comp (measurable_id.prodMk measurable_const)
  have m := ((hv y).sub (hv x)).cos
  have i : Integrable (fun a => cos (φ a y - φ a x)) ρ := by
    refine Integrable.of_bound m.aestronglyMeasurable 1 ?_
    filter_upwards with a
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  have e := integral_mono i (integrable_const (1 : ℝ)) (fun a => Real.cos_le_one _)
  rw [integral_const, smul_eq_mul, mul_one] at e
  exact e

/-- Fourier saving from tube escape and off-tube oscillation after
integrating over the fresh flag. Neither measure is renormalized. -/
theorem phase_bound {φ : A → Q → ℝ} (h : Measurable (uncurry φ))
    (hp : ν.real univ ≤ 1) (hr : ρ.real univ ≤ 1)
    (tube : Q → Set Q) (mi : ∀ y, MeasurableSet (tube y))
    {b c : ℝ} (bp : 0 ≤ b) (cp : 0 ≤ c)
    (small : ∀ y, ν.real (tube y) ≤ b)
    (osc : ∀ y x, x ∉ tube y → kernel ρ φ y x ≤ c) :
    (∫ a, square ν (φ a) ∂ρ) ≤ b + c := by
  rw [expand h]
  exact pair_bound ν hp (kernel ρ φ) tube mi
    (int_cos h).integral_prod_right bp cp small
    (fun y x _ => (kernel_trivial h y x).trans hr) osc

/-- The comparison factor is bounded by one even in the absence of
directional decay. This is the low horizontal frequency bound. -/
theorem phase_trivial {φ : A → Q → ℝ} (h : Measurable (uncurry φ))
    (hp : ν.real univ ≤ 1) (hr : ρ.real univ ≤ 1) :
    (∫ a, square ν (φ a) ∂ρ) ≤ 1 := by
  have hb : ∀ _y : Q, ν.real ∅ ≤ 0 := fun _ => by simp
  simpa only [zero_add] using phase_bound h hp hr (fun _ => ∅)
    (fun _ => MeasurableSet.empty) le_rfl zero_le_one hb
    (fun y x _ => (kernel_trivial h y x).trans hr)

end FlagRecovery.Energy
