import ProposalBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Predict

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem split_moment {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hgood : ∀ x ∉ s, g x ≤ a) :
    (∫ x, g x ^ t ∂μ) ≤ a ^ t + μ.real s := by
  have hi : Integrable (fun x => a ^ t + s.indicator 1 x) μ :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator hs)
  have h := integral_mono_of_nonneg
    (ae_of_all μ (fun x => Real.rpow_nonneg (hg x) t)) hi
  have hpoint (x : Ω) : g x ^ t ≤ a ^ t + s.indicator 1 x := by
    by_cases hh : x ∈ s
    · rw [indicator_of_mem hh, Pi.one_apply]
      have h1 := Real.rpow_le_rpow (hg x) (hg' x) ht.le
      rw [Real.one_rpow] at h1
      exact h1.trans (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
    · rw [indicator_of_notMem hh, add_zero]
      exact Real.rpow_le_rpow (hg x) (hgood x hh) ht.le
  refine (h (ae_of_all μ hpoint)).trans ?_
  have hs1 : Integrable (s.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [integral_add (integrable_const _) hs1,
    integral_indicator_one hs, integral_const, probReal_univ, one_smul]

/-- Ball mass estimates give the correct power in the moment when the
moment order is close to one. No pair-energy estimate is needed. -/
theorem finite_scale_moment {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) {D T a t C : ℝ}
    (hT : 0 ≤ T) (ht : 0 < t) (hC : 0 ≤ C) (hsmall : D * t ≤ a)
    (hgood : ∀ x ∉ s, g x ≤ Real.exp (-D * T))
    (hbad : μ.real s ≤ C * Real.exp (-a * T)) :
    (∫ x, g x ^ t ∂μ) ≤ (1 + C) * Real.exp (-D * T * t) := by
  refine (split_moment (μ := μ) hg hg' hs (Real.exp_pos _).le ht hgood).trans ?_
  rw [add_mul, one_mul, ← Real.exp_mul]
  exact add_le_add le_rfl (hbad.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hsmall hT])) hC))

theorem finite_scale_log {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    {s : Set Ω} (hs : MeasurableSet s) {D T a t C : ℝ}
    (hT : 0 < T) (ht : 0 < t) (hC : 0 ≤ C) (hsmall : D * t ≤ a)
    (hgood : ∀ x ∉ s, g x ≤ Real.exp (-D * T))
    (hbad : μ.real s ≤ C * Real.exp (-a * T)) (hi : 0 < ∫ x, g x ^ t ∂μ) :
    D - Real.log (1 + C) / (T * t) ≤ -Real.log (∫ x, g x ^ t ∂μ) / (T * t) := by
  have h := Real.log_le_log hi
    (finite_scale_moment hg hg' hs hT.le ht hC hsmall hgood hbad)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (mul_pos hT ht)]
  linarith

end Predict
end FlagRecovery.Records
