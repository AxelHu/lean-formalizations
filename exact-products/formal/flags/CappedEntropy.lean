import CappedPaths

/-! A code bound at each value of the report. Zero probability leaves are
allowed. There is no uniform bound on the depth of a path. -/

noncomputable section
namespace FlagRecovery.Cap
open Finset Real

variable {L ι : Type*} [Fintype L]
    (p b : L → ℝ) (s : L → Finset ι) (J : L → ι → ℝ) (k : ℝ)

def entropy : ℝ := ∑ x, p x * (-log (p x))

def boundary : ℝ := ∑ x, p x * b x

def interior : ℝ := ∑ x, p x * trimmed (s x) (J x) k

/-- The hypotheses on charges are needed only at leaves of positive mass. -/
structure Accounts : Prop where
  mass : ∀ x, 0 ≤ p x
  cost : ∀ x, 0 < p x → 0 ≤ b x
  steps : ∀ x, 0 < p x → ∀ i ∈ s x, 0 ≤ J x i
  chain : ∀ x, 0 < p x → -log (p x) ≤ b x + ∑ i ∈ s x, J x i

variable {p b s J k}

theorem Accounts.restore (a : Accounts p b s J) (kp : 0 < k)
    {h : ℝ} (hp : 0 ≤ h) (size : (Fintype.card L : ℝ) ≤ exp h) :
    entropy p ≤ boundary p b + (1+h/k) * interior p s J k + 1 := by
  have pay : (Fintype.card L : ℝ) * exp (-h) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos _)).mpr size
  calc
    entropy p ≤ ∑ x, (p x * b x +
        (1+h/k) * (p x * trimmed (s x) (J x) k) + exp (-h)) := by
      apply sum_le_sum
      intro x _
      rcases (a.mass x).eq_or_lt with z | pos
      · simp only [← z, zero_mul, mul_zero, add_zero, zero_add]
        exact (exp_pos _).le
      · exact recover (s x) (J x) k pos (a.cost x pos) hp
          (a.steps x pos) kp (a.chain x pos)
    _ ≤ _ := by
      unfold boundary interior
      rw [sum_add_distrib,sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add le_rfl pay

theorem Accounts.positive (a : Accounts p b s J) (kp : 0 < k) :
    0 ≤ boundary p b ∧ 0 ≤ interior p s J k := by
  constructor
  · apply sum_nonneg
    intro x _
    rcases (a.mass x).eq_or_lt with z | pos
    · simp [← z]
    · exact mul_nonneg pos.le (a.cost x pos)
  · apply sum_nonneg
    intro x _
    rcases (a.mass x).eq_or_lt with z | pos
    · simp [← z]
    · exact mul_nonneg pos.le (nonneg _ _ _ (a.steps x pos) kp)

theorem positive (mass : ∀ x, p x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ entropy p :=
  sum_nonneg fun x _ => mul_nonneg (mass x).1
    (neg_nonneg.mpr (log_nonpos (mass x).1 (mass x).2))

end FlagRecovery.Cap
