module
public import PrefixChoice.Arithmetic
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Losing at least a factor two in each group of 4p faults
-/

@[expose] public section
namespace PrefixChoice.Delay

private theorem twice_bound {r : ℚ} {n : ℕ}
    (hr : 0 ≤ r) (hu : r ≤ 1) (hn : (n : ℚ)*(1-r) = 1) :
    r^n ≤ (1/2 : ℚ) := by
  have h := one_add_mul_le_pow (show -(2 : ℚ) ≤ 1-r by linarith) n
  rw [hn] at h
  have a := mul_le_mul_of_nonneg_right h (pow_nonneg hr n)
  rw [← mul_pow] at a
  have h₁ : 0 ≤ (1+(1-r))*r := mul_nonneg (by linarith) hr
  have h₂ : (1+(1-r))*r ≤ 1 := by nlinarith [sq_nonneg (1-r)]
  linarith only [a, pow_le_one₀ (n := n) h₁ h₂]

theorem rate_half (p : ℕ) [Fact p.Prime] : rate p (1/2) ^ (4*p) ≤ (1/2 : ℚ) := by
  obtain ⟨ha,hb⟩ := rate_range (t := 1/2) (by norm_num) (by norm_num) p
  apply twice_bound ha hb
  have hp : (0 : ℚ) < 2*p := by linarith [prime_ge_one p]
  have hh : rate p (1/2) * (2*p) = 2*p + 1/2 - 1 := div_mul_cancel₀ _ hp.ne'
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hh]

theorem budget_bound {p m s v : ℕ} [Fact p.Prime] (h : 4*p*(s+1+v) ≤ m) :
    rate p (1/2) ^ m ≤ (1/2 : ℚ)^(s+1) * (1/2 : ℚ)^v := by
  obtain ⟨ha,hb⟩ := rate_range (t := 1/2) (by norm_num) (by norm_num) p
  refine (pow_le_pow_of_le_one ha hb h).trans ?_
  rw [pow_mul,← pow_add]
  exact pow_le_pow_left₀ (pow_nonneg ha _) (rate_half p) _

theorem budget_lt {p m s v a k M : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hm : M ≤ 2^s * k) (h : 4*p*(s+1+v) ≤ m)
    (ha : (a : ℚ)*(1/2)^v ≤ (M : ℚ)*rate p (1/2)^m) : a < k := by
  have hlo := ha.trans (mul_le_mul_of_nonneg_left (budget_bound h) (Nat.cast_nonneg M))
  rw [← mul_assoc] at hlo
  have h₁ := le_of_mul_le_mul_right hlo (by positivity)
  have h₂ : (M : ℚ) ≤ 2^s*k := by exact_mod_cast hm
  have h₃ : (0 : ℚ) < k := by exact_mod_cast hk
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (pow_nonneg (by norm_num) _))
  have he : (2 : ℚ)^s * k * (1/2)^(s+1) = k * (1/2 : ℚ) := by
    rw [pow_succ,mul_assoc,mul_comm (k : ℚ),← mul_assoc,← mul_assoc,← mul_pow]
    norm_num [mul_comm]
  rw [he] at h₄
  exact_mod_cast (show (a : ℚ) < k by linarith)

end PrefixChoice.Delay
