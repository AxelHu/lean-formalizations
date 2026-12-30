import WalkWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Quantitative conversion of the finite geometric iteration to a power. -/

noncomputable section
namespace FlagRecovery.SmallBall

namespace Parameters
variable {a V : ℝ} (s : Parameters a V)

def base := 2*(8*s.C)^2

theorem large : 1 < s.base := by
  unfold base
  nlinarith only [s.positive]

theorem shrink : 0 < factor s.C ∧ factor s.C < 1 := by
  have c : 0 < s.C := by linarith only [s.positive]
  unfold factor
  constructor
  · apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    linarith only [s.positive]
  · exact sub_lt_self _ (by positivity)

theorem budget (R : ℝ) (k : ℕ) :
    (s.H+1)*R^2 + (s.H+1)*(8*s.C*R)^2*s.base^k ≤
      (s.H+1)*R^2*s.base^(k+1) := by
  have a₁ : 1 ≤ (8*s.C)^2 := by nlinarith only [s.positive]
  have a₂ := one_le_pow₀ (n := k) s.large.le
  have a₃ := one_le_mul_of_one_le_of_one_le a₁ a₂
  have a₄ : 0 ≤ (s.H+1)*R^2 := mul_nonneg (by linarith only [s.time]) (sq_nonneg R)
  rw [pow_succ s.base k]
  have e : s.base = 2*(8*s.C)^2 := rfl
  linarith only [mul_le_mul_of_nonneg_left a₃ a₄,
    congrArg (fun x => (s.H+1)*R^2*s.base^k*x) e]

def exponent := Real.log (factor s.C) / Real.log (s.base⁻¹)

theorem exponent_pos : 0 < s.exponent := by
  have b := s.large
  exact div_pos_of_neg_of_neg (Real.log_neg s.shrink.1 s.shrink.2)
    (Real.log_neg (by positivity) (inv_lt_one_of_one_lt₀ b))

theorem calibration (k : ℕ) : (s.base⁻¹ ^ k) ^ s.exponent = factor s.C ^ k := by
  have b := s.large
  have p : 0 < s.base⁻¹ := by positivity
  have t : s.base⁻¹ ^ s.exponent = factor s.C := by
    have g := Real.log_neg p (inv_lt_one_of_one_lt₀ b)
    rw [Real.rpow_def_of_pos p, exponent, mul_div_cancel₀ _ g.ne, Real.exp_log s.shrink.1]
  rw [← Real.rpow_natCast_mul p.le, mul_comm, Real.rpow_mul p.le, t, Real.rpow_natCast]

theorem power {B n P : ℝ} (b : 0 < B) (np : 0 < n) (h : P ≤ 1)
    (test : ∀ k : ℕ, B * s.base^k ≤ n → P ≤ factor s.C ^ k) :
    P ≤ (s.base * B / n) ^ s.exponent := by
  have a₁ := s.large
  have sp : 0 < s.base := by linarith
  by_cases hn : n ≤ B
  · apply h.trans
    exact Real.one_le_rpow ((one_le_div np).mpr
      (hn.trans (le_mul_of_one_le_left b.le a₁.le))) s.exponent_pos.le
  obtain ⟨k,t,u⟩ := exists_nat_pow_near_of_lt_one (div_pos b np)
    ((div_le_one np).mpr (not_le.mp hn).le) (inv_pos.mpr sp) (inv_lt_one_of_one_lt₀ a₁)
  have k₁ : B * s.base^k ≤ n := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ np (by positivity), one_mul] at u
    exact u
  have k₂ : s.base⁻¹ ^ k ≤ s.base * B / n := by
    rw [pow_succ, ← div_eq_mul_inv, div_lt_iff₀ sp] at t
    rw [mul_comm (B/n), ← mul_div_assoc] at t
    exact t.le
  apply (test k k₁).trans
  rw [← s.calibration]
  exact Real.rpow_le_rpow (by positivity) k₂ s.exponent_pos.le

end Parameters
end FlagRecovery.SmallBall
