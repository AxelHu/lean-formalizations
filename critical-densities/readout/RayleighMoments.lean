import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! ### ReadRayleigh -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! The residual endpoint distribution is specified by its tail.
We calculate the constants rather than postulating its variance. -/

open MeasureTheory Set Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → ℝ}

structure Rayleigh (μ : Measure Ω) (R : Ω → ℝ) : Prop where
  nonnegative : ∀ ω, 0 ≤ R ω
  integrable : Integrable R μ
  square : Integrable (fun ω => R ω ^ 2) μ
  tail : ∀ t : ℝ, 0 < t → μ.real {ω | t < R ω} = exp (-(1/2 : ℝ) * t ^ 2)

namespace Rayleigh

theorem mean (h : Rayleigh μ R) : (∫ ω, R ω ∂μ) = √(π / 2) := by
  rw [h.integrable.integral_eq_integral_meas_lt (Filter.Eventually.of_forall h.nonnegative)]
  have he : (∫ t in Ioi (0 : ℝ), μ.real {ω | t < R ω}) =
      ∫ t in Ioi (0 : ℝ), exp (-(1/2 : ℝ) * t ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => h.tail t ht)
  rw [he, integral_gaussian_Ioi]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  ring

theorem second (h : Rayleigh μ R) : (∫ ω, R ω ^ 2 ∂μ) = 2 := by
  rw [h.square.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun ω => sq_nonneg (R ω))]
  have he : (∫ t in Ioi (0 : ℝ), μ.real {ω | t < R ω ^ 2}) =
      ∫ t in Ioi (0 : ℝ), exp (-(1/2 : ℝ) * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    change 0 < t at ht
    have hset : {ω | t < R ω ^ 2} = {ω | √t < R ω} := by
      ext ω
      exact (Real.sqrt_lt ht.le (h.nonnegative ω)).symm
    change μ.real {ω | t < R ω ^ 2} = _
    rw [hset, h.tail (√t) (by positivity), Real.sq_sqrt ht.le]
  rw [he, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0)]
  norm_num

theorem centered_second [IsProbabilityMeasure μ] (h : Rayleigh μ R) :
    (∫ ω, (R ω - √(π / 2)) ^ 2 ∂μ) = 2 - π / 2 := by
  simp_rw [show ∀ x : ℝ, (x - √(π / 2)) ^ 2 =
      x ^ 2 - (2 * √(π / 2)) * x + (√(π / 2)) ^ 2 by intro x; ring]
  have hmul : Integrable (fun ω => (2 * √(π / 2)) * R ω) μ := h.integrable.const_mul _
  have hsub : Integrable (fun ω => R ω ^ 2 - 2 * √(π / 2) * R ω) μ := h.square.sub hmul
  rw [integral_add hsub (integrable_const ((√(π / 2)) ^ 2)), integral_sub h.square hmul, integral_const_mul,
    h.mean, h.second, integral_const, probReal_univ, one_smul]
  nlinarith [Real.sq_sqrt (show 0 ≤ π / 2 by positivity)]

end Rayleigh

end CriticalReadout
end

/-! ### ReadVariance -/

noncomputable section

open scoped Classical BigOperators

namespace CriticalReadout

/-! First and second moments of a translated sum of a Rayleigh
coordinate and a centered noise coordinate. Zero covariance suffices. -/

open MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R G : Ω → ℝ}

structure OrthogonalNoise (μ : Measure Ω) (R G : Ω → ℝ) (v : ℝ) : Prop where
  integrable : Integrable G μ
  square : Integrable (fun ω => G ω ^ 2) μ
  cross : Integrable (fun ω => R ω * G ω) μ
  mean : ∫ ω, G ω ∂μ = 0
  second : ∫ ω, G ω ^ 2 ∂μ = v
  zero : ∫ ω, R ω * G ω ∂μ = 0

variable {v : ℝ}

def target (b r a : ℝ) := b + r * (a * √(π / 2))

def population (b r a : ℝ) (R G : Ω → ℝ) (ω : Ω) :=
  b + r * (a * R ω + G ω)

namespace OrthogonalNoise

theorem average [IsProbabilityMeasure μ] (h : OrthogonalNoise μ R G v)
    (hr : Rayleigh μ R) (b r a : ℝ) :
    (∫ ω, population b r a R G ω ∂μ) = target b r a := by
  have ha : Integrable (fun ω => a * R ω) μ := hr.integrable.const_mul a
  have hb : Integrable (fun ω => a * R ω + G ω) μ := ha.add h.integrable
  unfold population target
  rw [integral_add (integrable_const b) (hb.const_mul r), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_add ha h.integrable,
    integral_const_mul, hr.mean, h.mean, add_zero]

theorem residual [IsProbabilityMeasure μ] (h : OrthogonalNoise μ R G v)
    (hr : Rayleigh μ R) (b r a : ℝ) :
    (∫ ω, (population b r a R G ω - target b r a) ^ 2 ∂μ) =
      r ^ 2 * (v + (2 - π / 2) * a ^ 2) := by
  let m := √(π / 2)
  have hq : Integrable (fun ω => (R ω - m) ^ 2) μ := by
    simp_rw [sub_sq]
    exact (hr.square.sub ((hr.integrable.const_mul 2).mul_const m)).add (integrable_const _)
  have hcross : Integrable (fun ω => R ω * G ω - m * G ω) μ :=
    h.cross.sub (h.integrable.const_mul _)
  have eq : ∀ ω, (population b r a R G ω - target b r a) ^ 2 =
      r ^ 2 * (G ω ^ 2 + a ^ 2 * (R ω - m) ^ 2 +
               (2*a) * (R ω * G ω - m * G ω)) := by
    intro ω
    unfold population target m
    ring
  simp_rw [eq]
  have hsum : Integrable (fun ω => G ω ^ 2 + a ^ 2 * (R ω - m) ^ 2) μ :=
    h.square.add (hq.const_mul _)
  rw [integral_const_mul, integral_add hsum (hcross.const_mul (2*a)),
    integral_add h.square (hq.const_mul (a ^ 2)), integral_const_mul,
    integral_const_mul, integral_sub h.cross (h.integrable.const_mul m),
    integral_const_mul, h.second, h.zero, h.mean]
  unfold m
  rw [hr.centered_second]
  ring

end OrthogonalNoise

end CriticalReadout
end
