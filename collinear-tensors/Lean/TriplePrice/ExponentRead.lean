module
public import TriplePrice.OddPrimeChannel
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K]

/-- A genuine polynomial evaluated with one further test on each
exponent. We keep the exponent natural until reading the digit. -/
def read (y : K) : K[X] →ₗ[K] (ℕ → K) →ₗ[K] K :=
  Polynomial.lsum fun i => LinearMap.toSpanSingleton K _
    (y^i • (LinearMap.proj i : (ℕ → K) →ₗ[K] K))

theorem formula (P : K[X]) (y : K) (f : ℕ → K) :
    read y P f = ∑ i ∈ P.support, P.coeff i*y^i*f i := by
  rw [read,Polynomial.lsum_apply,Polynomial.sum_def,LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  simp [mul_assoc]

theorem term (a y : K) (i : ℕ) (f : ℕ → K) :
    read y (monomial i a) f = a*y^i*f i := by
  rw [read,Polynomial.lsum_apply, sum_monomial_index _ _ (by simp)]
  simp [mul_assoc]

theorem read_one (y : K) (f : ℕ → K) : read y 1 f = f 0 := by
  simpa using term 1 y 0 f

theorem read_const (P : K[X]) (a y : K) (f : ℕ → K) :
    read y (P * Polynomial.C a) f = a * read y P f := by
  rw [mul_comm, C_mul', map_smul, LinearMap.smul_apply,smul_eq_mul]

theorem read_shift (P : K[X]) (y : K) (f : ℕ → K) :
    read y (P * X) f = y * read y P (fun n => f (n+1)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [add_mul,map_add,LinearMap.add_apply,mul_add,hp,hq]
  | monomial i a =>
    rw [monomial_mul_X,term,term,pow_succ]
    ring

theorem read_power (P : K[X]) (y : K) (f : ℕ → K) (k : ℕ) :
    read y (P * X^k) f = y^k * read y P (fun n => f (n+k)) := by
  induction k generalizing f with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,read_shift,ih,pow_succ]
    simp only [Nat.add_assoc, mul_left_comm, mul_assoc]

theorem step (P : K[X]) (a y : K) (f : ℕ → K) (k : ℕ) :
    read y (P * (X^k - Polynomial.C a)) f =
      y^k * read y P (fun n => f (n+k)) - a * read y P f := by
  rw [mul_sub,map_sub,LinearMap.sub_apply,read_power,read_const]

end TriplePrice.Charged.Moments
