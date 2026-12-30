import Sampling
import WindowPaths

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan


/-- H bounds an unchanged prefix, u bounds a change. A length j
    change costs at most u r^(3j) in mean. a is a free parameter. -/
structure Rates where
  H : ℝ
  u : ℝ
  r : ℝ
  a : ℝ
  base : 1 ≤ H
  jump : 0 ≤ u
  decay : 0 < r
  lower : r < a
  upper : a < 1

namespace Rates
variable (L : Rates) {N n : ℕ}

def charge (d : ℕ) := if d = 0 then L.H else L.u
def first := L.u * L.a / (1 - L.a)
def total := L.H + L.first
def ratio := L.r / L.a

theorem H_pos : 0 < L.H := lt_of_lt_of_le zero_lt_one L.base
theorem a_pos : 0 < L.a := L.decay.trans L.lower
theorem r_lt : L.r < 1 := L.lower.trans L.upper
theorem ratio_pos : 0 < L.ratio := div_pos L.decay L.a_pos
theorem ratio_lt : L.ratio < 1 := (div_lt_one L.a_pos).mpr L.lower
theorem first_nn : 0 ≤ L.first :=
  div_nonneg (mul_nonneg L.jump L.a_pos.le) (sub_pos.mpr L.upper).le
theorem total_pos : 0 < L.total := add_pos_of_pos_of_nonneg L.H_pos L.first_nn

theorem charge_nn (d : ℕ) : 0 ≤ L.charge d := by
  unfold charge
  split
  · exact L.H_pos.le
  exact L.jump

def cost (q : Paths N n) := ∏ i ∈ range n, L.charge (digit q i)
def price (q : Paths N n) := L.cost q * L.a ^ (∑ i ∈ range n, digit q i)

theorem cost_nn (q : Paths N n) : 0 ≤ L.cost q := prod_nonneg fun _ _ => L.charge_nn _
theorem price_nn (q : Paths N n) : 0 ≤ L.price q :=
  mul_nonneg (L.cost_nn _) (pow_nonneg L.a_pos.le _)

theorem price_identity (q : Paths N n) :
    L.cost q * L.r ^ (∑ i ∈ range n, digit q i) =
      L.ratio ^ (∑ i ∈ range n, digit q i) * L.price q := by
  rw [price, ratio, div_pow, mul_left_comm, ← div_pow,
      ← mul_pow, div_mul_cancel₀ _ L.a_pos.ne']

theorem price_push (d : Fin (N+1)) (q : Paths N n) :
    L.price (push d q) = L.charge d * L.a ^ d.val * L.price q := by
  unfold price cost
  rw [prod_range_succ', sum_range_succ']
  simp only [push_more, push_head, pow_add]
  ring

theorem first_bounds (N : ℕ) :
    (∑ i ∈ range N, L.u * L.a ^ (i+1)) ≤ L.first := by
  have h : (∑ i ∈ range N, L.a ^ i) * (1 - L.a) = 1 - L.a ^ N := by
    have eq := geom_sum_mul L.a N
    rw [show (1 : ℝ) - L.a = -(L.a - 1) by ring, mul_neg, eq]
    ring
  have rewrite_sum : (∑ i ∈ range N, L.u * L.a ^ (i+1)) =
      L.u * L.a * ∑ i ∈ range N, L.a ^ i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [rewrite_sum, first, le_div_iff₀ (sub_pos.mpr L.upper), mul_assoc, h]
  exact mul_le_of_le_one_right (mul_nonneg L.jump L.a_pos.le)
    (sub_le_self _ (pow_nonneg L.a_pos.le _))

theorem all_choices (N : ℕ) :
    (∑ d : Fin (N+1), L.charge d * L.a ^ d.val) ≤ L.total := by
  rw [Fin.sum_univ_eq_sum_range (fun i => L.charge i * L.a ^ i), sum_range_succ']
  simp only [charge, if_pos, Nat.succ_ne_zero, if_false, pow_zero, mul_one, total]
  rw [add_comm]
  exact add_le_add_right (L.first_bounds N) _

theorem positive_choices (N : ℕ) :
    (∑ d : Fin (N+1), if 0 < d.val then L.charge d * L.a ^ d.val else 0) ≤
      L.first := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if 0 < i then L.charge i * L.a ^ i else 0),
      sum_range_succ']
  simpa [charge] using L.first_bounds N

end Rates

end Scan

end FlagRecovery.Pressure
