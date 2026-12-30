import JumpBound
import BlockIncrease
import Mathlib.Tactic.FieldSimp

/-! Subtracting a bounded, predictable centre on an event.
The hypotheses can be expressed using tests on events of the past,
without any choice of a disintegration. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {D Z : Ω → ℝ} {C R : ℝ}

/-- Bounds for an increment D on an interval chosen for radius R. -/
structure Jump (μ : Measure Ω) (m : MeasurableSpace Ω) (D : Ω → ℝ) (C R : ℝ) : Prop where
  sub : m ≤ m₀
  seen : Measurable[m₀] D
  square : Integrable (fun x => D x ^ 2) μ
  first : Integrable D μ
  orth : ∀ (S : Set Ω), MeasurableSet[m] S → ∀ f : Ω → ℝ,
    Measurable[m] f → (∀ x, |f x| ≤ 1) → (∫ x in S, f x * D x ∂μ) = 0
  low : ∀ (S : Set Ω), MeasurableSet[m] S →
    4*R * μ.real S ≤ ∫ x in S, |D x| ∂μ
  high : ∀ (S : Set Ω), MeasurableSet[m] S →
    (∫ x in S, D x ^ 2 ∂μ) ≤ C*R^2 * μ.real S

def hit (D Z : Ω → ℝ) (R : ℝ) : Set Ω := {x | |D x + Z x| ≤ R}

omit m₀ in
theorem mside (h : Measurable[m] Z) : Measurable[m] (fun x => side (Z x)) := by
  letI : MeasurableSpace Ω := m
  exact Measurable.ite (measurableSet_le measurable_const h) measurable_const measurable_const

namespace Jump
variable (j : Jump μ m D C R) (hz : Measurable[m] Z)
include j hz

omit [IsFiniteMeasure μ] in
theorem readable : MeasurableSet (hit D Z R) :=
  Occupation.band_measurable (m := m₀) _ (Measurable.add j.seen (show Measurable Z from hz.mono j.sub le_rfl))

theorem near {S : Set Ω} (hs : MeasurableSet[m] S)
    (c : 0 < C) (r : 0 < R) :
    μ.real (S ∩ hit D Z R) ≤ (1-1/C) * μ.real S := by
  have a := j.sub S hs
  have b := j.readable hz
  let f := fun x => side (Z x)
  have mf : Measurable[m] f := mside hz
  have t : Integrable (f*D) μ := by
    apply j.first.bdd_mul (c := 1) (mf.mono j.sub le_rfl).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, show |f x| = 1 from unit _]
  have i := (j.first.abs.add t).const_mul (C*R)
  have p : Integrable ((hit D Z R).indicator (fun _ => C^2*R^2)) μ :=
    (integrable_const _).indicator b
  have u := (integrable_const (μ := μ) (2*C*R^2 + C^2*R^2))
  have v := setIntegral_mono_on (i.add p).integrableOn (j.square.add u).integrableOn a
    (fun x _ => by
      simp only [Pi.add_apply, Pi.mul_apply, hit, indicator, mem_setOf_eq]
      exact close c r (D x) (Z x))
  erw [integral_add i.integrableOn p.integrableOn, integral_const_mul,
    integral_add j.first.abs.integrableOn t.integrableOn,
    j.orth S hs f mf (fun _ => (unit _).le),
    setIntegral_indicator b, setIntegral_const, smul_eq_mul,
    integral_add j.square.integrableOn u.integrableOn, setIntegral_const, smul_eq_mul] at v
  apply le_of_mul_le_mul_right _ (show 0 < C^2*R^2 by positivity)
  have e : (1/C) * (C^2*R^2) = C*R^2 := by field_simp
  linarith only [v, j.high S hs, mul_le_mul_of_nonneg_left (j.low S hs)
    (mul_pos c r).le, congrArg (fun z => z*μ.real S) e]

theorem strip {S : Set Ω} (hs : MeasurableSet[m] S)
    {A : ℝ} (r : 0 < R) (d : 2 ≤ A) (away : ∀ x ∈ S, A*R ≤ |Z x|) :
    μ.real (S ∩ hit D Z R) ≤ 4*C/A^2 * μ.real S := by
  have a := j.sub S hs
  have b := j.readable hz
  have i : Integrable ((hit D Z R).indicator (fun _ => (A*R)^2)) μ :=
    (integrable_const _).indicator b
  have v := setIntegral_mono_on i.integrableOn (j.square.const_mul 4).integrableOn a
    (fun x hx => by
      simp only [hit,indicator,mem_setOf_eq]
      exact far r (away x hx) d)
  rw [setIntegral_indicator b, setIntegral_const, smul_eq_mul, integral_const_mul, mul_pow] at v
  have da : 0 < A := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos r 2)
  linarith only [v, j.high S hs]

end Jump
end FlagRecovery.SmallBall
