import DensityLayers

noncomputable section
namespace FlagRecovery.Density

open MeasureTheory Filter Set
open scoped Topology

namespace Comparison

open Real Set

variable {α : Type} [MeasurableSpace α] {μ ν : Measure α} {g : α → ℝ} {F A : Set α}
    {M b a L t : ℝ}

/-- Power comparison obtained by balancing the small-value and large-value
terms. The case of a zero numerator is included. -/
theorem optimize {u v : ℝ} (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (hl : 0 ≤ L)
    (h : ∀ t : ℝ, 0 < t → u ≤ M * t ^ b + L * (v / t) ^ a) :
    u ≤ (M + L) * v ^ (a*b/(a+b)) := by
  have he (x : ℝ) (hx : 0 < x) (hx' : v ≤ x) :
      u ≤ (M+L)*x^(a*b/(a+b)) := by
    let θ := a/(a+b)
    have ht := rpow_pos_of_pos hx θ
    have h₁ : (x ^ θ) ^ b = x ^ (a*b/(a+b)) := by
      rw [← rpow_mul hx.le]
      unfold θ
      rw [div_mul_eq_mul_div]
    have h₂ : (x / x^θ)^a = x ^ (a*b/(a+b)) := by
      have hid : (1-θ)*a = a*b/(a+b) := by
        unfold θ
        rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div]
        apply (eq_div_iff (by positivity : a+b ≠ 0)).mpr
        ring
      rw [← hid,rpow_mul hx.le,rpow_sub hx,rpow_one]
    have h₃ := rpow_le_rpow (div_nonneg hv ht.le)
      (div_le_div_of_nonneg_right hx' ht.le) ha.le
    rw [add_mul]
    exact (h _ ht).trans (add_le_add (by rw [h₁]) (mul_le_mul_of_nonneg_left
      (h₃.trans_eq h₂) hl))
  have he' : Tendsto (fun n : ℝ => v + exp (-n)) atTop (nhds v) := by
    simpa only [add_zero] using (tendsto_exp_neg_atTop_nhds_zero.const_add v)
  have hpow := he'.rpow_const (p:=a*b/(a+b)) (Or.inr (by positivity))
  exact ge_of_tendsto' (hpow.const_mul (M+L))
    (fun n => he _ (add_pos_of_nonneg_of_pos hv (exp_pos _))
      (le_add_of_nonneg_right (exp_pos _).le))

end Comparison
end FlagRecovery.Density
