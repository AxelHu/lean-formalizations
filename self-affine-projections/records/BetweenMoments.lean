import PrefixEnergy

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response
open Finset

theorem split_power {x R t : ℝ} (hx : 0 ≤ x) (hR : 0 < R)
    (ht : 1 ≤ t) (ht' : t ≤ 2) :
    x ^ t ≤ R ^ (t - 1) * x + R ^ (t - 2) * x^2 := by
  rcases eq_or_lt_of_le hx with h | h
  · subst x
    have hpos : t ≠ 0 := by linarith
    simp [Real.zero_rpow hpos]
  rcases le_total x R with hl | hr
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hx hl (sub_nonneg.mpr ht)) hx
    rwa [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne'] at hp
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ = x ^ (t - 2) * x^2 := by
        rw [← Real.rpow_two, ← Real.rpow_add h, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR hr (sub_nonpos.mpr ht')) (sq_nonneg _)

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem mix_one (s : Finset ι) {z : ι → ℂ} {f : ι → Ω → ℝ}
    {p : ι → ℝ} {A : ℝ} (hp : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (hint : ∀ i ∈ s, Integrable (f i) μ)
    (h1 : ∀ i ∈ s, (∫ x, |f i x| ∂μ) ≤ A) :
    (∫ x, ‖mix s z f x‖ ∂μ) ≤ A * ∑ i ∈ s, p i := by
  have hi : ∀ i ∈ s, Integrable (fun x => ‖z i‖ * |f i x|) μ :=
    fun i h => (hint i h).abs.const_mul _
  calc
    _ ≤ ∫ x, ∑ i ∈ s, ‖z i‖ * |f i x| ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
        (integrable_finset_sum s hi)
      apply ae_of_all
      intro x
      simpa only [mix, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_sum_le s (fun i => z i * (f i x : ℂ))
    _ ≤ _ := by
      rw [integral_finset_sum s hi, Finset.mul_sum]
      apply sum_le_sum
      intro i h
      rw [integral_const_mul, mul_comm A]
      exact mul_le_mul (hp i h) (h1 i h) (integral_nonneg (fun _ => abs_nonneg _))
        ((norm_nonneg _).trans (hp i h))

theorem mix_norm_integrable (s : Finset ι) (z : ι → ℂ) {f : ι → Ω → ℝ}
    (hint : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ‖mix s z f x‖) μ := by
  have h : Integrable (mix s z f) μ := by
    exact integrable_finset_sum s
      (fun i hi => ((hint i hi).ofReal (𝕜 := ℂ)).const_mul (z i))
  exact h.norm

theorem interpolate {g : Ω → ℂ} {A B R t : ℝ}
    (h1 : Integrable (fun x => ‖g x‖) μ)
    (h2 : Integrable (fun x => ‖g x‖ ^ 2) μ)
    (lo : (∫ x, ‖g x‖ ∂μ) ≤ A)
    (hi : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ B * R)
    (hR : 0 < R) (ht : 1 ≤ t) (ht' : t ≤ 2) :
    (∫ x, ‖g x‖ ^ t ∂μ) ≤ (A+B) * R ^ (t-1) := by
  calc
    _ ≤ ∫ x, R ^ (t-1) * ‖g x‖ + R ^ (t-2) * ‖g x‖ ^ 2 ∂μ := by
      exact integral_mono_of_nonneg
        (ae_of_all _ (fun x => Real.rpow_nonneg (norm_nonneg _) t))
        ((h1.const_mul _).add (h2.const_mul _))
        (ae_of_all _ (fun x => split_power (norm_nonneg (g x)) hR ht ht'))
    _ ≤ R ^ (t-1) * A + R ^ (t-2) * (B * R) := by
      rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left lo (by positivity))
        (mul_le_mul_of_nonneg_left hi (by positivity))
    _ = _ := by
      have h : R ^ (t - 2) * R = R ^ (t-1) := by
        rw [show t - 2 = t - 1 - 1 by ring, Real.rpow_sub_one hR.ne', div_mul_cancel₀ _ hR.ne']
      rw [show R^(t-2) * (B * R) = B * (R^(t-2) * R) by ring, h]
      ring

end Response
end FlagRecovery.Records
