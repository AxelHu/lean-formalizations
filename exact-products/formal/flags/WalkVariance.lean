import WalkSteps

/-! Conditional upper bound on the second moment of any piece. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

namespace Walk
variable (p : Walk μ X a V L)
include p

omit [IsFiniteMeasure μ] in
theorem cross (i h : ℕ) :
    Integrable (diff X i h * diff X (i+h) 1) μ := by
  refine ((p.squared i h).add (p.square (i+h))).mono'
    ((p.measurable i h).mul (p.measurable (i+h) 1)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Pi.mul_apply, Pi.add_apply]
  have g := sq_nonneg (diff X i h x - diff X (i+h) 1 x)
  have u := sq_nonneg (diff X i h x + diff X (i+h) 1 x)
  apply abs_le.mpr
  constructor <;> linarith only [g,u]

theorem variance (i h : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S) :
    (∫ x in S, (diff X i h x)^2 ∂μ) ≤ h * V * μ.real S := by
  induction h with
  | zero => simp
  | succ h ih =>
    have b := p.mono (Nat.le_add_right i h) S hs
    have t := p.test_step _ b (p.visible i h) (p.cross i h)
    have e := (p.cross i h).const_mul 2
    rw [diff_next, Nat.cast_succ]
    simp only [Pi.add_apply, add_sq', mul_assoc]
    erw [integral_add ((p.squared i h).add (p.square (i+h))).integrableOn e.integrableOn,
      integral_add (p.squared i h).integrableOn (p.square (i+h)).integrableOn,
      integral_const_mul, t]
    linarith only [p.second _ b, ih]

theorem central (i h : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    (r : 0 < R) (wide : 2*(h:ℝ)*V ≤ R^2) :
    μ.real S ≤ 2 * μ.real (S ∩ {x | |diff X i h x| ≤ R}) := by
  have t := p.variance i h hs
  have m : MeasurableSet ({x | |diff X i h x| ≤ R}) :=
    Occupation.band_measurable _ (p.measurable i h)
  have g : Integrable (({x | |diff X i h x| ≤ R}).indicator (fun _ => R^2)) μ :=
    (integrable_const _).indicator m
  have u := setIntegral_mono_on (integrable_const (R^2)) ((p.squared i h).add g).integrableOn
    (p.sub i _ hs) (fun x _ => by
      rw [Pi.add_apply]
      by_cases k : x ∈ {x | |diff X i h x| ≤ R}
      · rw [indicator_of_mem k]
        linarith only [sq_nonneg (diff X i h x)]
      · rw [indicator_of_notMem k, add_zero]
        change ¬ |diff X i h x| ≤ R at k
        simpa only [sq_abs] using pow_le_pow_left₀ r.le (not_le.mp k).le 2)
  erw [setIntegral_const, smul_eq_mul, integral_add (p.squared i h).integrableOn g.integrableOn,
    setIntegral_indicator m, setIntegral_const, smul_eq_mul] at u
  apply le_of_mul_le_mul_left _ (pow_pos r 2)
  linarith only [t,u,mul_le_mul_of_nonneg_right wide
    (measureReal_nonneg (s := S) (μ := μ))]

end Walk
end FlagRecovery.SmallBall
