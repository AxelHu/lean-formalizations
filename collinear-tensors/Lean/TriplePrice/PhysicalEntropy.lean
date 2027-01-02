module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

/-!
# A single physical cut

Here s is the increasing list of negative logarithms of the nonzero
singular values. Zero probabilities are allowed. The KL term belongs
to the actual physical cut used at this place.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Flags
open Finset Real

variable {J : Type*} [Fintype J]

def entropy (q : J → ℝ) := -∑ j, q j * log (q j)
def divergence (q r : J → ℝ) := ∑ j, q j * (log (q j) - log (r j))

theorem gibbs {q r : J → ℝ} (hq : ∀ j, 0 ≤ q j) (hr : ∀ j, 0 < r j)
    (h₁ : ∑ j, q j = 1) (h₂ : ∑ j, r j = 1) :
    0 ≤ divergence q r ∧ (divergence q r = 0 ↔ q = r) := by
  have hh (j) (hn : q j ≠ r j) : q j - r j < q j * (log (q j) - log (r j)) := by
    rcases (hq j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_sub]
      exact neg_lt_zero.mpr (hr j)
    have hne : r j / q j ≠ 1 := fun h => hn ((div_eq_one_iff_eq hp.ne').mp h).symm
    have hl := mul_lt_mul_of_pos_right
      (log_lt_sub_one_of_pos (div_pos (hr j) hp) hne) hp
    rw [log_div (hr j).ne' hp.ne', sub_mul (r j / q j), div_mul_cancel₀ _ hp.ne'] at hl
    linarith
  by_cases h : q = r
  · simp [h, divergence]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have lt : ∑ j, (q j - r j) < divergence q r := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,hh i hi⟩
    by_cases hj : q j = r j
    · simp [hj]
    exact (hh j hj).le
  rw [sum_sub_distrib,h₁,h₂,sub_self] at lt
  exact ⟨lt.le,iff_of_false lt.ne' h⟩

def spectrum (c : ℝ) (s : J → ℝ) (j : J) := exp (-2 * (s j + c))

theorem physical_identity {q : J → ℝ} (hq : ∑ j, q j = 1) (c : ℝ) (s : J → ℝ) :
    ∑ j, q j * s j =
      (entropy q + divergence q (spectrum c s)) / 2 - c := by
  have he (j) : q j * (log (q j) - log (spectrum c s j)) =
      q j * log (q j) + 2 * (q j * s j) + 2 * (q j * c) := by
    rw [spectrum, log_exp]
    ring
  simp only [entropy, divergence, he, sum_add_distrib, ← mul_sum, ← sum_mul, hq]
  ring

theorem cut_bound {q : J → ℝ} (hn : ∀ j, 0 ≤ q j) (hq : ∑ j, q j = 1)
    {c : ℝ} {s : J → ℝ} (hs : ∑ j, spectrum c s j = 1) :
    entropy q / 2 - c ≤ ∑ j, q j * s j := by
  have h := (gibbs hn (show ∀ j, 0 < spectrum c s j from fun j => exp_pos _) hq hs).1
  rw [physical_identity hq c s]
  linarith

variable {I : Type*} [Fintype I] [Nonempty I]

theorem choose_cut (a f : I → ℝ) (ha : ∀ i, 0 ≤ a i) (D : ℝ) (hD : 0 < D)
    (h : ∑ i, a i = D) :
    ∃ i, (∑ j, a j * f j) / (2*D) ≤ f i / 2 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  refine ⟨i, (div_le_iff₀ (mul_pos zero_lt_two hD)).mpr ?_⟩
  have hl : ∑ j, a j * f j ≤ ∑ j, a j * f i :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (ha j)
  rw [← sum_mul,h] at hl
  linarith only [hl]

end TriplePrice.Flags
