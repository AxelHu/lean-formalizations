module
public import PrefixChoice.TradeObserve
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Differentiating the polynomial semigroup of a noisy observation
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

open Polynomial

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι]

/-- A polynomial family on one closed component. There is no sign
condition, not even on the off-diagonal derivative. -/
structure Channel (ι 𝕜 : Type) [Fintype ι] [Field 𝕜] where
  K : ι → ι → 𝕜[X]
  mult : ∀ x z : ι, ∀ s t : 𝕜,
    ∑ y, eval s (K x y) * eval t (K y z) = eval (s*t) (K x z)
  diag : ∀ x z, eval 1 (K x z) = if x = z then 1 else 0
  uniform : ∀ x z v, eval 0 (K x z) = eval 0 (K x v)
  symm : ∀ x z, K x z = K z x
  total : ∀ x, ∑ z, K x z = 1

namespace Channel

variable (T : Channel ι 𝕜)

def rate (x z : ι) : 𝕜 := eval 1 (derivative (T.K x z))

theorem equal_rate (x y : ι) : T.rate x y = T.rate y x := by
  unfold rate
  rw [T.symm x y]

variable [Infinite 𝕜]

theorem composition (x z : ι) (t : 𝕜) :
    (∑ y, T.K x y * C (eval t (T.K y z))) = (T.K x z).comp (X * C t) := by
  apply Polynomial.funext
  intro s
  simp only [eval_finsetSum,eval_comp,eval_mul,eval_C,eval_X]
  exact T.mult x z s t

theorem equation (x z : ι) :
    (∑ y, C (T.rate x y) * T.K y z) = X * derivative (T.K x z) := by
  apply Polynomial.funext
  intro t
  have e := congrArg (fun p : 𝕜[X] => eval 1 (derivative p)) (T.composition x z t)
  simpa only [derivative_sum,derivative_mul,derivative_C,derivative_X,
    eval_finsetSum,eval_mul,eval_C,eval_X,eval_comp,derivative_comp,rate,
    zero_mul,mul_zero,one_mul,add_zero] using e

theorem two_steps (x z : ι) :
    ∑ y, T.rate x y * T.rate y z =
    T.rate x z + eval 1 (derivative (derivative (T.K x z))) := by
  have e := congrArg (fun p : 𝕜[X] => eval 1 (derivative p)) (T.equation x z)
  simpa only [derivative_sum,derivative_C_mul,derivative_mul,derivative_C,derivative_X,
    eval_finsetSum,eval_add,eval_mul,eval_C,eval_X,rate,zero_mul,mul_zero,one_mul,
    zero_add] using e

omit [Infinite 𝕜] in
theorem rate_zero (x : ι) : ∑ z, T.rate x z = 0 := by
  have e := congrArg (fun p : 𝕜[X] => eval 1 (derivative p)) (T.total x)
  simpa only [derivative_sum,eval_finsetSum,derivative_one,eval_zero,rate] using e

end Channel

end PrefixChoice.Rigid
