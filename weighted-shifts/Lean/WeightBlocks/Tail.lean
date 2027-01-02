module
public import WeightBlocks.Adaptive

/-!
# The logarithmic payment and its one-sided Laplace transform
There is no pointwise upper bound by the logarithm of the total price.
-/

@[expose] public section
namespace WeightBlocks.Pool
noncomputable section
open Finset Real
variable {F : Type*} [Fintype F] {p a : F → ℝ} {h g : ℝ}

structure Price (p a : F → ℝ) (h g : ℝ) : Prop where
  p_nonneg : ∀ x, 0 ≤ p x
  p_sum : ∑ x, p x = 1
  a_nonneg : ∀ x, 0 ≤ a x
  h_high : 1 ≤ h
  a_sum : ∑ x, p x * a x = h
  weight : ∑ x, p x * exp (a x) = exp g

theorem offset_sum (d : Price p a h g) (u : ℝ) :
    ∑ x, p x * exp (a x-u) = exp (g-u) := by
  simp only [exp_sub, div_eq_mul_inv, ← mul_assoc, ← sum_mul, d.weight]

theorem Price.ge (d : Price p a h g) : h ≤ g := by
  have ht := sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (add_one_le_exp (a x-h)) (d.p_nonneg x))
  rw [offset_sum d h] at ht
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    d.a_sum, d.p_sum, one_mul, sub_self, zero_add] at ht
  exact sub_nonneg.mp (one_le_exp_iff.mp ht)

theorem bound_square (x : ℝ) (hx : 0 ≤ x) (hg : 0 ≤ g) :
    x^2 ≤ 2*g*x + 16*exp (x-g) := by
  rcases le_total x (2*g) with he|he
  · linarith only [mul_le_mul_of_nonneg_right he hx, exp_pos (x-g)]
  have hh : x ≤ 4*exp (x/4) := by linarith only [add_one_le_exp (x/4)]
  have h₁ := pow_le_pow_left₀ hx hh 2
  rw [mul_pow,sq (exp _),← exp_add] at h₁
  have h₂ := exp_le_exp.mpr (show x/4+x/4 ≤ x-g by linarith only [he])
  linarith only [h₁,h₂,mul_nonneg hg hx]

theorem Price.second (d : Price p a h g) :
    ∑ x, p x * a x ^ 2 ≤ 18*g*h := by
  have hg : 0 ≤ g := by linarith only [d.h_high,d.ge]
  have hb := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
    (bound_square (a x) (d.a_nonneg x) hg) (d.p_nonneg x))
  simp only [mul_add,mul_left_comm (p _) (2*g),mul_left_comm (p _) 16,
    sum_add_distrib,← mul_sum,d.a_sum,offset_sum d,sub_self,exp_zero] at hb
  have h₁ := one_le_mul_of_one_le_of_one_le (d.h_high.trans d.ge) d.h_high
  linarith only [h₁,hb]

theorem exp_quadratic (u : ℝ) (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hq : 0 ≤ 1-u+u^2 := by nlinarith only [sq_nonneg (u-1/2)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp u) hq
  linarith only [hh,pow_nonneg hu 3]

theorem Price.transform (d : Price p a h g) (v : ℝ) (hv : 0 ≤ v) :
    ∑ x, p x * exp (-(v * a x)) ≤ exp (-v*h + v^2*(18*g*h)) := by
  have hb := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
    (exp_quadratic (v * a x) (mul_nonneg hv (d.a_nonneg x))) (d.p_nonneg x))
  simp only [mul_pow,mul_add,mul_sub,mul_one,mul_left_comm (p _) v,
    mul_left_comm (p _) (v^2),sum_add_distrib,sum_sub_distrib,← mul_sum,d.p_sum,d.a_sum] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left d.second (sq_nonneg v),
    add_one_le_exp (-v*h + v^2*(18*g*h))]

end
end WeightBlocks.Pool
