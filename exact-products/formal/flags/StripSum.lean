import JumpBound
import Mathlib.Tactic.FieldSimp

/-! The comparison for one strip telescopes in the strip number. -/

noncomputable section
namespace FlagRecovery.SmallBall

def savings (C M n : ℝ) := 16*C/M^2 * (1-1/n)

variable {C M n : ℝ}

theorem next_strip (c : 0 < C) (a : 0 < M) (h : 1 ≤ n) :
    savings C M n + 2 * (4*C / (n*M)^2) ≤ savings C M (n+1) := by
  have p : 0 < n := by linarith
  have h₁ : n+1 ≤ 2*n := by linarith
  unfold savings
  rw [mul_pow]
  field_simp
  linarith only [h₁]

theorem savings_limit (c : 1 ≤ C) (h : M = 8*C) (p : 0 < n) :
    savings C M n ≤ 1 / (2*C) := by
  have cp : 0 < C := by linarith
  have a : 0 < M := by linarith
  have low : 16*C / M^2 ≤ 1 / (2*C) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), h]
    nlinarith only [sq_nonneg C]
  exact le_trans (mul_le_of_le_one_right (by positivity) (by
    linarith only [one_div_pos.mpr p])) low

end FlagRecovery.SmallBall
