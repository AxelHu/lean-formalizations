import TimeWeight
import WalkSteps

/-! Predictable weights for the signed remainder calculation. -/

noncomputable section
namespace FlagRecovery.Barrier
open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℝ} {K s : ℝ}

omit [IsFiniteMeasure μ] in
theorem product (hm : m ≤ m₀) (mf : Measurable[m] f) (b : ∀ x, 0 ≤ f x ∧ f x ≤ K)
    (ig : Integrable g μ) : Integrable (f*g) μ := by
  apply ig.bdd_mul (c := K) (mf.mono hm le_rfl).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (b x).1]
  exact (b x).2

theorem weighted {h : Ω → ℝ} (hm : m ≤ m₀) (mf : Measurable[m] f)
    (b : ∀ x, 0 ≤ f x ∧ f x ≤ K) (ig : Integrable g μ) (ih : Integrable h μ)
    (e : μ[g | m] ≤ᵐ[μ] μ[h | m]) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x * h x ∂μ) := by
  change (∫ x, (f*g) x ∂μ) ≤ (∫ x, (f*h) x ∂μ)
  rw [← integral_condExp hm, ← integral_condExp (f := f*h) hm]
  apply integral_mono_ae integrable_condExp integrable_condExp
  filter_upwards [condExp_mul_of_stronglyMeasurable_left mf.stronglyMeasurable
    (product hm mf b ig) ig, condExp_mul_of_stronglyMeasurable_left mf.stronglyMeasurable
    (product hm mf b ih) ih,e] with x hg hh u
  rw [hg,hh]
  exact mul_le_mul_of_nonneg_left u (b x).1

theorem integrable (p : 1 ≤ s) (h : Measurable f) :
    Integrable (fun x => weight s (f x)) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono' ?_ ?_
  · exact (measurable_const.div (measurable_const.add (h.pow_const 2))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (bounds p (f x)).1]
    exact (bounds p (f x)).2.1

omit m₀ in
theorem readable (s : ℝ) (h : Measurable[m] f) :
    Measurable[m] (fun x => slope s (f x)) ∧
    Measurable[m] (fun x => upper s (f x)) ∧ Measurable[m] (fun x => lower s (f x)) := by
  letI : MeasurableSpace Ω := m
  have d := (measurable_const (a := s)).add (h.pow_const 2)
  refine ⟨(measurable_const.mul h).div (d.pow_const 2),?_,?_⟩
  · exact (measurable_const.mul (h.pow_const 2)).div (measurable_const.mul (d.pow_const 2))
  · exact measurable_const.div (measurable_const.mul (d.pow_const 2))

end FlagRecovery.Barrier
