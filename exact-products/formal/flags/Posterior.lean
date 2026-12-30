import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A change of posterior on a tail fibre. No entropy continuity,
pointwise lower bounds on posterior weights or independence between
the cell and the tail are assumed. The logarithm is natural. -/

noncomputable section
namespace FlagRecovery.Posterior
open Set MeasureTheory Real

/-- The individual term in the log-sum inequality. -/
def rent (p q : ℝ) := p * log (p/q) - p + q

theorem variational {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ac : 0 < p → 0 < q) (u : ℝ) :
    u * p ≤ rent p q + (exp u - 1) * q := by
  rcases hp.eq_or_lt with h | h
  · subst p
    unfold rent
    nlinarith [mul_nonneg (exp_pos u).le hq]
  have k := ac h
  have a := Real.log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos u) k) h)
  rw [Real.log_div (by positivity) h.ne', Real.log_mul (exp_pos u).ne' k.ne',
      Real.log_exp] at a
  have b := mul_le_mul_of_nonneg_right a h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at b
  unfold rent
  rw [Real.log_div h.ne' k.ne']
  linarith

variable {T R Z : Type*} [Fintype R]

def accepted (p : T → R → ℝ) (E : R → Set T) (t : T) :=
  ∑ r, (E r).indicator (fun x => p x r) t

def divergence (p q : T → R → ℝ) (t : T) :=
  ∑ r, p t r * log (p t r / q t r)

/-- Transfer for any event involving the rival and the actual tail. -/
theorem transfer {p q : T → R → ℝ} (E : R → Set T) (t : T)
    (hp : ∀ r, 0 ≤ p t r) (hq : ∀ r, 0 ≤ q t r)
    (ac : ∀ r, 0 < p t r → 0 < q t r)
    (one : ∑ r, p t r = 1) (one' : ∑ r, q t r = 1) (u : ℝ) :
    u * accepted p E t ≤ divergence p q t + exp u * accepted q E t := by
  have h : divergence p q t = ∑ r, rent (p t r) (q t r) := by
    simp only [divergence, rent, Finset.sum_add_distrib, Finset.sum_sub_distrib, one, one']
    ring
  rw [h]
  unfold accepted
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : t ∈ E r
  · rw [indicator_of_mem hr, indicator_of_mem hr]
    linarith [variational (hp r) (hq r) (ac r) u, hq r]
  · rw [indicator_of_notMem hr, indicator_of_notMem hr]
    simpa using variational (hp r) (hq r) (ac r) 0

variable (q : Z → R → ℝ) (A : Z → R → Set T)
def envelope (s : Finset Z) (t : T) : ℝ :=
  ∑ z ∈ s, ∑ r, (A z r).indicator (fun _ => q z r) t

/-- Freeze the weights in each possible cell before forgetting membership
in that cell. The exceptional deletion may be part of E or of A. -/
theorem dominate (s : Finset Z) (c : T → Z) (E : R → Set T)
    (hq : ∀ z r, 0 ≤ q z r) (t : T)
    (cover : ∀ r, t ∈ E r → c t ∈ s ∧ t ∈ A (c t) r) :
    accepted (q ∘ c) E t ≤ envelope q A s t := by
  unfold accepted envelope
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro r _
  have nn (z : Z) (_ : z ∈ s) : 0 ≤ (A z r).indicator (fun _ => q z r) t :=
    indicator_nonneg (fun _ _ => hq z r) _
  by_cases hr : t ∈ E r
  · obtain ⟨hc, ha⟩ := cover r hr
    rw [indicator_of_mem hr]
    have h := Finset.single_le_sum nn hc
    rw [indicator_of_mem ha] at h
    exact h
  · rw [indicator_of_notMem hr]
    exact Finset.sum_nonneg nn

variable [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]

theorem envelope_bound (s : Finset Z)
    (hq : ∀ z r, 0 ≤ q z r) (hs : ∀ z ∈ s, ∑ r, q z r = 1)
    (meas : ∀ z ∈ s, ∀ r, MeasurableSet (A z r)) {a : ℝ}
    (small : ∀ z ∈ s, ∀ r, ν.real (A z r) ≤ a) :
    Integrable (envelope q A s) ν ∧ (∫ t, envelope q A s t ∂ν) ≤ s.card * a := by
  let f (z : Z) (r : R) := (A z r).indicator (fun _ : T => q z r)
  have int (z) (hz : z ∈ s) (r : R) (_ : r ∈ Finset.univ) :
      Integrable (f z r) ν :=
    (integrable_const _).indicator (meas z hz r)
  have row (z) (hz : z ∈ s) := integrable_finset_sum Finset.univ (int z hz)
  refine ⟨integrable_finset_sum s row, ?_⟩
  unfold envelope
  rw [integral_finset_sum s row]
  calc
    _ ≤ ∑ _z ∈ s, a := by
      apply Finset.sum_le_sum
      intro z hz
      rw [integral_finset_sum _ (int z hz)]
      calc
        _ ≤ ∑ r, a * q z r := by
          apply Finset.sum_le_sum
          intro r _
          unfold f
          rw [integral_indicator_const _ (meas z hz r), smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (small z hz r) (hq z r)
        _ = a := by rw [← Finset.mul_sum, hs z hz, mul_one]
    _ = _ := by simp

/-- The scale parameter u can grow linearly with word length. This estimate
is fibrewise and may be averaged *before* dividing by u. -/
theorem posterior_bound (p : T → R → ℝ) (s : Finset Z) (c : T → Z)
    (E : R → Set T) (u : ℝ)
    (hp : ∀ t r, 0 ≤ p t r) (hq : ∀ z r, 0 ≤ q z r)
    (one : ∀ t, ∑ r, p t r = 1) (one' : ∀ z, ∑ r, q z r = 1)
    (ac : ∀ᵐ t ∂ν, ∀ r, 0 < p t r → 0 < q (c t) r)
    (cover : ∀ t r, t ∈ E r → c t ∈ s ∧ t ∈ A (c t) r)
    (meas : ∀ z ∈ s, ∀ r, MeasurableSet (A z r)) {a : ℝ}
    (small : ∀ z ∈ s, ∀ r, ν.real (A z r) ≤ a)
    (int : Integrable (accepted p E) ν)
    (ik : Integrable (divergence p (q ∘ c)) ν) :
    u * (∫ t, accepted p E t ∂ν) ≤
      (∫ t, divergence p (q ∘ c) t ∂ν) + exp u * (s.card * a) := by
  obtain ⟨im, hb⟩ := envelope_bound q A s hq (fun z _ => one' z) meas small
  have h := integral_mono_ae (int.const_mul u) (ik.add (im.const_mul (exp u)))
  have h' : ∀ᵐ t ∂ν, u * accepted p E t ≤
      divergence p (q ∘ c) t + exp u * envelope q A s t := by
    filter_upwards [ac] with t ht
    exact (transfer (p := p) (q := q ∘ c) E t (hp t) (hq (c t)) ht
      (one t) (one' (c t)) u).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (dominate q A s c E hq t (cover t)) (exp_pos u).le))
  specialize h h'
  simp only [Pi.add_apply, integral_add ik (im.const_mul (exp u)), integral_const_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (exp_pos u).le))

end FlagRecovery.Posterior
