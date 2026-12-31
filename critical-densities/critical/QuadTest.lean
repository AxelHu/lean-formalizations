import CantorLocal
import Mathlib.LinearAlgebra.Vandermonde

/-!
For a general quadratic there are nine nonconstant monomials.
Their distinct multipliers give a finite test, valid with arbitrary
signs. The distance-specific four-test result does not need this.
-/
noncomputable section
namespace Critical.Cantor.Quad

abbrev Coeff := Fin 9 → ℝ

def eval (p : Coeff) (x : Point) : ℝ :=
  (p 0*x 0 + p 1*x 1 + p 2*x 2) +
  (p 3*(x 0*x 0) + p 4*(x 1*x 1) + p 5*(x 2*x 2)) +
  (p 6*(x 0*x 1) + p 7*(x 0*x 2) + p 8*(x 1*x 2))

def bases : Coeff :=
  ![3/5, 1/2, 45/101, (3/5)*(3/5), (1/2)*(1/2), (45/101)*(45/101),
      (3/5)*(1/2), (3/5)*(45/101), (1/2)*(45/101)]

def slopes (p : Coeff) : Coeff :=
  let a := 3/5 + 5*r
  ![p 0*a, p 1*r, p 2*r, p 3*(2*a), p 4*(2*r), p 5*(2*r),
    p 6*(a+r), p 7*(a+r), p 8*(2*r)]

theorem distinct : Function.Injective bases := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [bases]

theorem slopes_ne {p : Coeff} (h : p ≠ 0) : slopes p ≠ 0 := by
  intro he
  apply h
  funext i
  have e := congrFun he i
  fin_cases i <;> norm_num [slopes,r] at e ⊢ <;> exact e

def derivative (p : Coeff) (n : ℕ) := ∑ i, slopes p i * bases i ^ n

theorem detects {p : Coeff} (h : p ≠ 0) :
    ∃ n : Fin 9, derivative p n ≠ 0 := by
  by_contra! b
  exact slopes_ne h (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero distinct b)

theorem sum9 (v : Coeff) : ∑ i, v i =
    v 0 + (v 1 + (v 2 + (v 3 + (v 4 + (v 5 + (v 6 + (v 7 + v 8))))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

variable {K : Set Point}

theorem eval_test (k : Attractor K) (p : Coeff) (n : ℕ) :
    ∃ a, Leading K (eval p ∘ shrink n ∘ right) a (derivative p n) := by
  have x := (row₀ k).multiple ((3/5)^n)
  have y := (row₁ k).multiple ((1/2)^n)
  have z := (row₂ k).multiple ((45/101)^n)
  have lin := ((x.multiple (p 0)).add (y.multiple (p 1))).add (z.multiple (p 2))
  have diag := (((x.mul x).multiple (p 3)).add
    ((y.mul y).multiple (p 4))).add ((z.mul z).multiple (p 5))
  have off := (((x.mul y).multiple (p 6)).add
    ((x.mul z).multiple (p 7))).add ((y.mul z).multiple (p 8))
  have w := (lin.add diag).add off
  suffices ∀ (a d : ℝ), Leading K (eval p ∘ shrink n ∘ right) a d →
      d = derivative p n → ∃ b, Leading K (eval p ∘ shrink n ∘ right) b (derivative p n) by
    apply this _ _ w
    rw [derivative,sum9]
    change _ = p 0*(3/5+5*r)*(3/5)^n + (p 1*r*(1/2)^n + (p 2*r*(45/101)^n +
      (p 3*(2*(3/5+5*r))*((3/5)*(3/5))^n + (p 4*(2*r)*((1/2)*(1/2))^n +
      (p 5*(2*r)*((45/101)*(45/101))^n + (p 6*((3/5+5*r)+r)*((3/5)*(1/2))^n +
      (p 7*((3/5+5*r)+r)*((3/5)*(45/101))^n + p 8*(2*r)*((1/2)*(45/101))^n)))))))
    simp only [mul_pow]
    ring
  intro a d lead hd
  exact ⟨a,hd ▸ lead⟩

end Critical.Cantor.Quad
