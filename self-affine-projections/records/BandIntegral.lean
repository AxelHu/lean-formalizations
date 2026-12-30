import BandPairs
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

/-! The integrated pair after freezing. Integration over the moving flag
is inside, so that cancellation takes place before taking absolute values.
The hypotheses on individual Fourier pieces are their square estimates. -/
namespace Band
open scoped ComplexConjugate

variable {Ξ Z : Type*} [MeasurableSpace Ξ] [MeasurableSpace Z]
  {μ : Measure Ξ} {ν : Measure Z}

def term (ν : Measure Z) (f g : Ξ → ℂ) (phase : Ξ → Z → ℂ) (x : Ξ) : ℝ :=
  (∫ z, f x * conj (g x) * phase x z ∂ν).re

omit [MeasurableSpace Ξ] in
theorem pointwise (ν : Measure Z) (f g : Ξ → ℂ) (phase : Ξ → Z → ℂ)
    {x : Ξ} {a b F : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F)
    (osc : ‖∫ z, phase x z ∂ν‖ ≤ F) :
    2 * a * b * term ν f g phase x ≤
      F * (b ^ 2 * ‖f x‖ ^ 2 + a ^ 2 * ‖g x‖ ^ 2) := by
  have hterm : term ν f g phase x ≤ ‖f x‖ * ‖g x‖ * F := by
    unfold term
    erw [integral_const_mul (μ := ν) (f x * conj (g x)) (phase x)]
    apply (le_abs_self _).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left osc (by positivity)
  refine (mul_le_mul_of_nonneg_left hterm (show 0 ≤ 2 * a * b by positivity)).trans ?_
  nlinarith [mul_nonneg hF (sq_nonneg (b * ‖f x‖ - a * ‖g x‖))]

theorem integral_pair (f g : Ξ → ℂ) (phase : Ξ → Z → ℂ)
    {a b L F : ℝ} (ha : 0 < a) (hb : 0 < b) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (f2 : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ L * a ^ 2)
    (g2 : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ L * b ^ 2)
    (osc : ∀ᵐ x ∂μ, ‖∫ z, phase x z ∂ν‖ ≤ F) :
    (∫ x, term ν f g phase x ∂μ) ≤ L * a * (F * b) := by
  by_cases ht : Integrable (term ν f g phase) μ
  · have hi := ((hf.const_mul (b ^ 2)).add (hg.const_mul (a ^ 2))).const_mul F
    have h := integral_mono_ae (ht.const_mul (2*a*b)) hi
      (osc.mono (fun _ hx => pointwise ν f g phase ha.le hb.le hF hx))
    simp only [Pi.add_apply] at h
    rw [integral_const_mul, integral_const_mul, integral_add (hf.const_mul (b ^ 2))
      (hg.const_mul (a ^ 2)), integral_const_mul, integral_const_mul] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2 * a * b by positivity)
    refine h.trans ?_
    calc
      _ ≤ F * (b ^ 2 * (L * a ^ 2) + a ^ 2 * (L * b ^ 2)) := by gcongr
      _ = _ := by ring
  · rw [integral_undef ht]
    positivity

end Band

end FlagRecovery.Records
