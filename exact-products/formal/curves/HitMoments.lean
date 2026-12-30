import TimePairs

/-! Interchange the starting point and the two sampling times.
The starting measure can be singular and need not be normalized. -/

noncomputable section
namespace FlagRecovery.Curve
open MeasureTheory Set Real Filter


abbrev times := clock.prod clock

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem cube_average {f : Ω → ℝ} (m : Measurable f) (p : ∀ x, 0 ≤ f x)
    {C : ℝ} (b : ∀ x, f x ≤ C) :
    (∫ x, f x ∂μ)^3 ≤ μ.real univ ^ 2 * ∫ x, (f x)^3 ∂μ := by
  have h := bounded (μ := μ) m p b
  have hp : 0 ≤ ∫ x, f x ∂μ := integral_nonneg p
  have h3 := bounded (μ := μ) (m.pow_const (3:ℕ))
    (fun x => pow_nonneg (p x) _) (C := C^3) (fun x => pow_le_pow_left₀ (p x) (b x) _)
  let a := ∫ x, f x ∂μ
  let r := μ.real univ
  have pr : 0 ≤ r := measureReal_nonneg
  have pa : 0 ≤ a := hp
  rcases pr.eq_or_lt with eq | lt
  · have ub : a ≤ r * C := (integral_mono h (integrable_const _) b).trans_eq (by
      rw [integral_const,smul_eq_mul])
    change a^3 ≤ r^2 * _
    rw [← eq, zero_mul] at ub
    rw [← eq, le_antisymm ub pa]
    simp
  have z : ∀ x, 3*a^2*r * f x ≤ r^3 * (f x)^3 + 2*a^3 := by
    intro x
    nlinarith only [mul_nonneg (sq_nonneg (r*f x-a))
        (add_nonneg (mul_nonneg pr (p x)) (show 0 ≤ 2*a by positivity))]
  have q := integral_mono (h.const_mul (3*a^2*r))
    ((h3.const_mul (r^3)).add (integrable_const (2*a^3))) z
  simp only [Pi.add_apply, integral_add (h3.const_mul (r^3)) (integrable_const (2*a^3)),
    integral_const_mul, integral_const, smul_eq_mul] at q
  apply le_of_mul_le_mul_left _ lt
  change 3*a^2*r*a ≤ r^3 * (∫ x, (f x)^3 ∂μ) + 2*(r*a^3) at q
  change r*a^3 ≤ r*(r^2*(∫ x, (f x)^3 ∂μ))
  linarith

def active (E : Set (Ω × ℝ)) (x : Ω) : Set ℝ := Prod.mk x ⁻¹' E

def length (E : Set (Ω × ℝ)) := ∫ x, clock.real (active E x) ∂μ

def twice (E : Set (Ω × ℝ)) (x : Ω) (p : ℝ × ℝ) :=
  (active E x ×ˢ active E x).indicator gap p

variable {E : Set (Ω × ℝ)} (h : MeasurableSet E)
include h

theorem twice_int : Integrable (Function.uncurry (twice E)) (μ.prod times) := by
  let A : Set (Ω × ℝ × ℝ) := {z | (z.1,z.2.1) ∈ E ∧ (z.1,z.2.2) ∈ E}
  have m : MeasurableSet A :=
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) h).inter
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) h)
  exact (gap_int.comp_snd μ).indicator m

theorem lower :
    (length μ E)^3 ≤ 8 * μ.real univ ^ 2 *
      ∫ p, ∫ x, twice E x p ∂μ ∂times := by
  rw [← integral_integral_swap (twice_int μ h)]
  have m : Measurable (fun x => clock.real (active E x)) :=
    (measurable_measure_prodMk_left (ν := clock) h).ennreal_toReal
  have hi (x : Ω) : clock.real (active E x) ≤ clock.real univ :=
    measureReal_mono (subset_univ _)
  have i := bounded (μ := μ) (m.pow_const (3:ℕ))
    (fun _ => pow_nonneg measureReal_nonneg _) (C := (clock.real univ)^3)
    (fun x => pow_le_pow_left₀ measureReal_nonneg (hi x) _)
  have l : (∫ x, (clock.real (active E x))^3 ∂μ) ≤
      ∫ x, 8 * ∫ p, twice E x p ∂times ∂μ := by
    refine integral_mono i ((twice_int μ h).integral_prod_left.const_mul 8) ?_
    intro x
    have a : MeasurableSet (active E x) := measurable_prodMk_left h
    change (clock.real (active E x)) ^ 3 ≤ 8 *
      ∫ p, (active E x ×ˢ active E x).indicator gap p ∂times
    rw [integral_indicator (a.prod a)]
    exact pair_lower _
  rw [integral_const_mul] at l
  exact (cube_average μ m (fun _ => measureReal_nonneg) hi).trans
    ((mul_le_mul_of_nonneg_left l (sq_nonneg _)).trans_eq (by ring))

end FlagRecovery.Curve
