import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restoring the charge along a path

The boundary cost stays outside the factor used to undo truncation.
The fallback code length h may depend on the leaf. Natural logarithms.
-/

noncomputable section
namespace FlagRecovery.Cap
open Finset Real

variable {ι : Type*} (s : Finset ι) (J : ι → ℝ) (k : ℝ)

def trimmed := ∑ i ∈ s, min (J i) k

theorem nonneg (jk : ∀ i ∈ s, 0 ≤ J i) (kp : 0 < k) : 0 ≤ trimmed s J k :=
  sum_nonneg fun i hi => le_min (jk i hi) kp.le

theorem dichotomy (jk : ∀ i ∈ s, 0 ≤ J i) (kp : 0 < k) :
    (∑ i ∈ s, J i) = trimmed s J k ∨ k ≤ trimmed s J k := by
  classical
  by_cases h : ∀ i ∈ s, J i ≤ k
  · exact Or.inl (sum_congr rfl fun i hi => (min_eq_left (h i hi)).symm)
  · push Not at h
    obtain ⟨i,hi,hh⟩ := h
    exact Or.inr ((min_eq_right hh.le).ge.trans
      (single_le_sum (f := fun u => min (J u) k)
        (fun u hu => le_min (jk u hu) kp.le) hi))

theorem excess {p h : ℝ} (pp : 0 < p) :
    p * (-log p - h) ≤ exp (-h) := by
  have e : -log p - h ≤ exp (-h - log p) := by
    linarith only [add_one_le_exp (-h - log p)]
  calc
    _ ≤ p * exp (-h - log p) := mul_le_mul_of_nonneg_left e pp.le
    _ = _ := by rw [exp_sub,exp_log pp,mul_div_cancel₀ _ pp.ne']

theorem recover {p b h : ℝ} (pp : 0 < p) (bp : 0 ≤ b) (hp : 0 ≤ h)
    (jk : ∀ i ∈ s, 0 ≤ J i) (kp : 0 < k)
    (chain : -log p ≤ b + ∑ i ∈ s, J i) :
    p * (-log p) ≤ p * b + (1+h/k) * (p * trimmed s J k) + exp (-h) := by
  have pos := nonneg s J k jk kp
  have hh : 0 ≤ h/k := by positivity
  have simple : p * b + (1+h/k) * (p * trimmed s J k) =
      p * (b + trimmed s J k + h/k * trimmed s J k) := by ring
  rw [simple]
  rcases dichotomy s J k jk kp with same | big
  · rw [same] at chain
    have h' := chain.trans (le_add_of_nonneg_right (mul_nonneg hh pos))
    exact (mul_le_mul_of_nonneg_left h' pp.le).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · have high : h ≤ b + trimmed s J k + h/k * trimmed s J k := by
      have hx := mul_le_mul_of_nonneg_left big hh
      rw [div_mul_cancel₀ _ kp.ne'] at hx
      exact hx.trans (le_add_of_nonneg_left (add_nonneg bp pos))
    have e := excess (h := h) pp
    linarith only [mul_le_mul_of_nonneg_left high pp.le,e]

end FlagRecovery.Cap
