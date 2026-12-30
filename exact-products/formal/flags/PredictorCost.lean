import CappedEntropy

/-! A simple entropy bound for a prediction with variable price.
The same estimate applies at a fixed price for the child list and
a growing price for the parent list. -/

noncomputable section
namespace FlagRecovery.Cap
open Real Finset

theorem competing {p : ℝ} (hp : 0 ≤ p) (t : ℝ) :
    p * (-log p) ≤ t*p + exp (-t) - p := by
  rcases hp.eq_or_lt with z | pos
  · simpa [← z] using (exp_pos (-t)).le
  have help := mul_le_mul_of_nonneg_left (add_one_le_exp (-t - log p)) pos.le
  rw [exp_sub,exp_log pos,mul_div_cancel₀ _ pos.ne'] at help
  linarith only [help]

variable {D : Type*} [Fintype D] {q : D → ℝ}

theorem predict (mass : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    (a : D) (t : ℝ) :
    entropy q ≤ t * (1 - q a) + Fintype.card D * exp (-t) := by
  classical
  calc
    _ ≤ ∑ i, (t * (q i - if i = a then q a else 0) +
          ((if i = a then (1:ℝ) else 0) + exp (-t)) - q i) := by
      apply sum_le_sum
      intro i _
      by_cases h : i = a
      · subst i
        simp only [if_true,sub_self,mul_zero,zero_add]
        have help := competing (mass a) 0
        rw [neg_zero,exp_zero] at help
        linarith only [help,exp_pos (-t)]
      · simp only [if_neg h,sub_zero,zero_add]
        exact competing (mass i) t
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib]
      simp [total]
      ring

variable {U : Type*} (nodes : Finset U) (p : U → D → ℝ) (w : U → ℝ)
    (pred : U → D)
    (wp : ∀ u ∈ nodes, 0 ≤ w u) (mass : ∀ u ∈ nodes, ∀ i, 0 ≤ p u i)
    (total : ∀ u ∈ nodes, ∑ i, p u i = 1)

def missed := ∑ u ∈ nodes, w u * (1-p u (pred u))

include wp mass total in
theorem price (t : ℝ) :
    ∑ u ∈ nodes, w u * entropy (p u) ≤
      t * missed nodes p w pred + (∑ u ∈ nodes, w u) * (Fintype.card D * exp (-t)) := by
  unfold missed
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro u hu
  refine (mul_le_mul_of_nonneg_left (predict (mass u hu) (total u hu) (pred u) t)
    (wp u hu)).trans_eq ?_
  ring

end FlagRecovery.Cap
