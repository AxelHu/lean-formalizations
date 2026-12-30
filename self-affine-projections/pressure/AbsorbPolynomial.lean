import ErrorMargins

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


open Real
variable {L : Rates} {N n j k l m t c : ℕ} {J D e δ M E G σ b κ η : ℝ}

def constant (M η : ℝ) := 3 * M^3 * (1 + (2+1/η)^2)

theorem absorb (hη : 0 < η) (n : ℕ) :
    1 + (((n+1:ℕ):ℝ)+1)^2 ≤ (1 + (2+1/η)^2) * exp (η*n)^2 := by
  have hp : 0 ≤ η*(n:ℝ) := by positivity
  have he := one_le_exp hp
  have hn : (n:ℝ) ≤ (1/η) * exp (η*n) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη, mul_comm]
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  have hu : ((n+1:ℕ):ℝ) + 1 ≤ (2+1/η)*exp (η*n) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  rw [add_mul, one_mul, ← mul_pow]
  exact add_le_add (one_le_pow₀ he) (pow_le_pow_left₀ (by positivity) hu _)

theorem exponential_error (hη : 0 < η)
    (h : Margins L (n+1) t k l c J D e δ M (exp (η*n))) (hj : j ≤ n+1) :
    fullError L (n+1) t j k l c J D e δ ≤ constant M η * exp (-η*n) := by
  have hm : 0 < M := zero_lt_one.trans_le h.big
  have hfull := (h.full hj).trans
    (mul_le_mul_of_nonneg_left (absorb hη n) (by positivity))
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos (η*n)) 3)
  refine hfull.trans_eq ?_
  rw [constant, neg_mul, exp_neg]
  have hx := exp_pos (η*n)
  field_simp

end Scan

end FlagRecovery.Pressure
