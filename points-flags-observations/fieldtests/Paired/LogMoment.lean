import Paired.Family
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # One exponent for an unbounded family of logarithmic tests -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Exponential

lemma exp_error (u : ℝ) :
    Real.exp u ≤ 1 + u + (Real.exp (|u|/2) - Real.exp (-(|u|/2)))^2 := by
  have sqexp (x : ℝ) : (Real.exp x - Real.exp (-x))^2 =
      Real.exp (x+x) + Real.exp (-x + -x) - 2 := by
    rw [sub_sq,← Real.exp_nat_mul,← Real.exp_nat_mul,
      mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    push_cast
    rw [show 2*x = x+x by ring,show 2*(-x) = -x + -x by ring]
    ring
  rw [sqexp,← neg_add,add_halves]
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
    linarith [Real.add_one_le_exp (-u)]
  rw [abs_of_nonpos h,neg_neg]
  linarith [Real.add_one_le_exp (-u)]

lemma exp_gap {r x t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t)
    (h : t ≤ r*x) : (Real.exp t - Real.exp (-t))^2 ≤ (2*r*Real.exp x)^2 := by
  have hk := convexOn_exp.2 (mem_univ x) (mem_univ (0:ℝ)) hr
    (sub_nonneg.mpr hr') (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,
    add_zero,Real.exp_zero] at hk
  apply pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_monotone (by linarith)))
  linarith [Real.exp_monotone h, Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

/-- A bound uniform over probes. The envelope has only one finite moment. -/
theorem exp_budget {r s u H : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 < s)
    (hH : 1 ≤ H) (hu : |u| ≤ 4 * Real.log H) :
    Real.exp (r*s/4*u) ≤ 1 + r*s/4*u + 4*r^2*H^s := by
  apply (exp_error _).trans
  apply add_le_add le_rfl
  have hh : |r*s/4*u|/2 ≤ r*(Real.log H*s/2) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ r*s/4 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hr hs.le)]
  apply (exp_gap hr hr' (by positivity) hh).trans
  rw [mul_pow,← Real.exp_nat_mul,Real.rpow_def_of_pos (zero_lt_one.trans_le hH)]
  push_cast
  rw [show 2*(Real.log H*s/2) = Real.log H*s by ring]
  exact le_of_eq (by ring)

end Exponential

section Negative

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {H f : W → ℝ} {s g r : ℝ}

omit [IsProbabilityMeasure p] in
lemma negative_usable (hg : 0 < g) (he : (∫ w, f w ∂p) ≤ -g) : Integrable f p := by
  by_contra h
  rw [integral_undef h] at he
  linarith

theorem tilt_integral (hh : ∀ w, 1 ≤ H w)
    (hs : 0 < s) (hi : Integrable (fun w ↦ H w ^ s) p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hg : 0 < g)
    (hf : ∀ w, |f w| ≤ 4 * Real.log (H w))
    (he : (∫ w, f w ∂p) ≤ -g) :
    Integrable (fun w ↦ Real.exp (r*s/4*f w)) p ∧
    (∫ w, Real.exp (r*s/4*f w) ∂p) ≤
      1 - r*s/4*g + 4*r^2*(∫ w, H w ^ s ∂p) := by
  let t := r*s/4
  have h₀ := (negative_usable hg he).const_mul t
  have h₁ : Integrable (fun w ↦ 1+t*f w) p := (integrable_const (μ := p) (1:ℝ)).add h₀
  have h₂ := hi.const_mul (4*r^2)
  have hup (w : W) := exp_budget hr hr' hs (hh w) (hf w)
  have hi' : Integrable (fun w ↦ Real.exp (t*f w)) p := by
    refine (h₁.add h₂).mono_nonneg ?_ (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ hup)
    exact Real.continuous_exp.comp_aestronglyMeasurable h₀.aestronglyMeasurable
  refine ⟨hi',?_⟩
  have ha := integral_mono hi' (h₁.add h₂) hup
  simp only [Pi.add_apply] at ha
  rw [integral_add h₁ h₂] at ha
  rw [integral_add (integrable_const _) h₀,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul] at ha
  unfold t at ha
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ r*s/4 by positivity)]

end Negative

section Common

variable {W : Type*} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {H : W → ℝ} {s g : ℝ}

theorem common_power (hh : ∀ w, 1 ≤ H w)
    (hs : 0 < s) (hi : Integrable (fun w ↦ H w ^ s) p) (hg : 0 < g) :
    ∃ α q : ℝ, 0 < α ∧ α ≤ 1 ∧ α ≤ s ∧ 0 ≤ q ∧ q < 1 ∧
    ∀ f : W → ℝ, (∀ w, |f w| ≤ 4 * Real.log (H w)) →
      (∫ w, f w ∂p) ≤ -g → Integrable (fun w ↦ Real.exp (α*f w)) p ∧
      (∫ w, Real.exp (α*f w) ∂p) ≤ q := by
  let C := ∫ w, H w ^ s ∂p
  have hc : 0 ≤ C := integral_nonneg (fun w ↦
    Real.rpow_nonneg (zero_le_one.trans (hh w)) _)
  let r := min 1 (min (1/s) (s*g/(32*(C+1))))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left ..
  have h₁ : r*s ≤ 1 := (le_div_iff₀ hs).mp ((min_le_right ..).trans (min_le_left ..))
  have h₂ : r*(32*(C+1)) ≤ s*g := (le_div_iff₀ (by positivity)).mp
    ((min_le_right ..).trans (min_le_right ..))
  refine ⟨r*s/4,max 0 (1-r*s*g/8),by positivity,by linarith,
    by nlinarith,le_max_left ..,max_lt zero_lt_one (by linarith [show 0 < r*s*g by positivity]),?_⟩
  intro f hf he
  obtain ⟨hj,hk⟩ := tilt_integral hh hs hi hr.le hr' hg hf he
  refine ⟨hj,hk.trans (le_trans ?_ (le_max_right ..))⟩
  change 1 - r*s/4*g + 4*r^2*C ≤ 1-r*s*g/8
  linarith [mul_le_mul_of_nonneg_left h₂ hr.le,sq_nonneg r]

end Common

end Paired
end
