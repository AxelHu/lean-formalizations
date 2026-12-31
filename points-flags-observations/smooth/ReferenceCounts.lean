import PairCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Counts
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A : ℕ → Set X} {I : Finset ℕ} {z L ε : ℝ}

theorem normalized (h : ∀ n, MeasurableSet (A n))
    (hz : z * mean μ A I = 1)
    (hp : cross μ A I I ≤ mean μ A I * mean μ A I + L * mean μ A I)
    :
    2 * ε * (∫ x, ‖z * sum A I x - 1‖ ∂μ) ≤ z * L + ε ^ 2 := by
  let u : X → ℝ := fun x => z * sum A I x - 1
  have hi : Integrable u μ := ((integrable_sum h I).const_mul z).sub (integrable_const _)
  have h₁ := (integrable_cross (μ := μ) h I I).const_mul (z*z)
  have h₂ := (integrable_sum (μ := μ) h I).const_mul (2*z)
  have h₃ := integrable_const (μ := μ) ((1:ℝ) + ε^2)
  have hm := integral_mono (hi.norm.const_mul (2*ε)) ((h₁.sub h₂).add h₃) (by
    intro x
    change 2*ε*‖u x‖ ≤ z*z*(sum A I x * sum A I x) - 2*z*sum A I x + (1+ε^2)
    rw [Real.norm_eq_abs]
    have ha := sq_nonneg (|u x| - ε)
    rw [sub_sq,sq_abs] at ha
    unfold u at *
    linarith)
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add (h₁.sub h₂) h₃] at hm
  simp only [Pi.sub_apply] at hm
  rw [integral_sub h₁ h₂,
      integral_const_mul,integral_const_mul,integral_const,integral_cross h,
      integral_sum h] at hm
  simp only [probReal_univ,one_smul] at hm
  apply hm.trans
  have hc := mul_le_mul_of_nonneg_left hp (mul_self_nonneg z)
  have ha : z*z*(mean μ A I * mean μ A I + L * mean μ A I) =
      (z*mean μ A I)^2 + z*L*(z*mean μ A I) := by ring
  rw [ha,hz] at hc
  linarith

end Counts
end FlagRecovery.Smooth
