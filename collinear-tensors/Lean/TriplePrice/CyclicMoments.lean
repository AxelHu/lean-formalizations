module
public import TriplePrice.OddPrimeChannel

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K I : Type*} [Field K] {p : ℕ} {ξ : K}

def q (ξ : K) (n : ℕ) := ∑ j ∈ range n, ξ^j

def moment (ξ : K) (l n : ℕ) := ∏ i ∈ range l, (q ξ n - q ξ i)

theorem q_step (ξ : K) (n : ℕ) : q ξ (n+1) = ξ*q ξ n + 1 := by
  unfold q
  rw [sum_range_succ',mul_sum,pow_zero]
  simp only [pow_succ']

theorem translate (ξ : K) (l n : ℕ) :
    moment ξ (l+1) (n+1) =
      ξ^(l+1)*moment ξ (l+1) n + (ξ^l*q ξ (l+1))*moment ξ l n := by
  have e (j : ℕ) : q ξ (n+1)-q ξ (j+1) = ξ*(q ξ n-q ξ j) := by
    rw [q_step,q_step]; ring
  have h₀ : q ξ 0 = 0 := by simp [q]
  unfold moment
  rw [prod_range_succ', prod_range_succ]
  simp only [e, prod_mul_distrib,prod_const,card_range,h₀,sub_zero]
  rw [q_step,q_step,pow_succ]
  ring

theorem mod_power (h : ξ^p = 1) (n : ℕ) : ξ^(n%p) = ξ^n := by
  calc
    _ = ξ^(n%p+p*(n/p)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem periodic (h : ξ^p = 1) (hn : ξ ≠ 1) (l n : ℕ) :
    moment ξ l (n+p) = moment ξ l n := by
  have he : q ξ (n+p) = q ξ n := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [q,q,geom_sum_mul,geom_sum_mul,pow_add,h,mul_one]
  simp only [moment,he]

theorem at_digit (h : ξ^p = 1) (hn : ξ ≠ 1) (Z : I → Fin p) (l n : ℕ)
    (x : I) (hx : (Z x).val = n%p) :
    qfall (coefficients I K ξ) Z l x = moment ξ l n := by
  have hb : bracket (coefficients I K ξ) Z x = q ξ n := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    have he := congrFun (digit_expansion (coefficients I K ξ) Z) x
    change (ξ-1)*_ = ξ^(Z x).val - 1 at he
    rw [he,hx,mod_power h, mul_comm (ξ-1),q,geom_sum_mul]
  unfold qfall moment
  rw [Finset.prod_apply]
  apply prod_congr rfl
  intro j _
  rw [Pi.sub_apply,hb,Finset.sum_apply]
  simp only [Pi.pow_apply]
  rfl

end TriplePrice.Charged.Moments
