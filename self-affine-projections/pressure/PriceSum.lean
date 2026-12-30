import PathCosts

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


namespace Rates
variable (L : Rates) {N n : ℕ}

theorem price_sum (N n : ℕ) :
    ∑ q : Paths N n, L.price q ≤ L.total ^ n := by
  induction n with
  | zero => simp [price, cost]
  | succ n ih =>
    rw [push_sum, pow_succ']
    simp only [price_push, ← mul_sum, ← sum_mul]
    exact mul_le_mul (L.all_choices N) ih
      (sum_nonneg fun _ _ => L.price_nn _) L.total_pos.le

theorem marked_price_sum (N n : ℕ) :
    (∑ q : Paths N (n+1), if 0 < digit q 0 then L.price q else 0) ≤
      L.first * L.total ^ n := by
  rw [push_sum]
  simp only [price_push, push_head, ← ite_zero_mul, ← mul_sum, ← sum_mul]
  refine mul_le_mul ?_ (L.price_sum N n)
    (sum_nonneg fun _ _ => L.price_nn _) L.first_nn
  simp only [ite_zero_mul]
  exact L.positive_choices N

theorem tail_price (k : ℕ) (q : Paths N n) (hq : k < ∑ i ∈ range n, digit q i) :
    L.cost q * L.r ^ (∑ i ∈ range n, digit q i) ≤ L.ratio ^ (k+1) * L.price q := by
  rw [L.price_identity]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one L.ratio_pos.le L.ratio_lt.le hq) (L.price_nn q)

theorem head_price (k : ℕ) (q : Paths N n)
    (hq : (∑ i ∈ range n, digit q i) ≤ k) :
    L.cost q ≤ (1 / L.a) ^ k * L.price q := by
  calc
    _ = (1 / L.a) ^ k * (L.cost q * L.a ^ k) := by
      rw [mul_left_comm, ← mul_pow, one_div, inv_mul_cancel₀ L.a_pos.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one L.a_pos.le L.upper.le hq)
        (L.cost_nn q))
      (pow_nonneg (div_nonneg zero_le_one L.a_pos.le) _)

end Rates

end Scan

end FlagRecovery.Pressure
