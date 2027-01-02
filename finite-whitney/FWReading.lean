import FWThreshold
import FWGrowth
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Polynomial

lemma root_inequalities (a r x : ℝ) :
    max r (dist a x) ≤ ‖(a:ℂ)+r*Complex.I-x‖ := by
  apply max_le
  · apply (le_abs_self _).trans
    simpa using Complex.abs_im_le_norm ((a:ℂ)+r*Complex.I-x)
  · rw [Real.dist_eq]
    simpa using Complex.abs_re_le_norm ((a:ℂ)+r*Complex.I-x)

/-- Adjustable bound on the complex disk allows monic products of
bounded length. This is a local inequality, prior to the sharp test. -/
def LocalPolynomialBound (A : Set ℝ) (a : ℝ) (q : ℕ) (u r C₀ : ℝ) : Prop :=
  ∀ P : ℂ[X], P.natDegree ≤ q →
    (∀ z : ℂ, ‖z-a‖ ≤ 1 → ‖P.eval z‖ ≤ (2:ℝ)^q) →
    ∀ v ≥ u, (∀ x ∈ A, ‖P.eval (x:ℂ)‖ ≤ v) →
      ‖P.eval (a+r*Complex.I)‖ ≤ C₀*v

theorem reads_of_polynomial {A : Set ℝ} {a u r C₀ : ℝ} {q : ℕ}
    (ha : ∀ x ∈ A, dist a x ≤ 1) (h : LocalPolynomialBound A a q u r C₀) :
    Reads A a q u r C₀ := by
  intro S hS hq v hv hsmall
  let P : ℂ[X] := ∏ x ∈ S, (X - C (x : ℂ))
  have hdeg : P.natDegree ≤ q := by
    apply (natDegree_prod_le _ _).trans
    simpa using hq
  have he (z : ℂ) : ‖P.eval z‖ = ∏ x ∈ S, ‖z-x‖ := by
    simp only [P,eval_prod,eval_sub,eval_X,eval_C,norm_prod]
  have hcx (z : ℂ) (hz : ‖z-a‖ ≤ 1) : ‖P.eval z‖ ≤ (2:ℝ)^q := by
    rw [he]
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hq)
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro x hx
    have ha' := ha x (hS x hx)
    have hax : ‖(a:ℂ)-x‖ ≤ 1 := by rwa [← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs, ← Real.dist_eq]
    linarith [norm_sub_le_norm_sub_add_norm_sub z (a:ℂ) x]
  have hreal (y) (hy : y ∈ A) : ‖P.eval (y:ℂ)‖ ≤ v := by
    rw [he]
    simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Real.dist_eq]
    exact hsmall y hy
  have hh := h P hdeg hcx v hv hreal
  rw [he] at hh
  exact (prod_le_prod (fun _ _ => le_max_of_le_right dist_nonneg)
    (fun x _ => root_inequalities a r x)).trans hh

end FiniteWhitney
