import WordComponents.Certificate
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-! Follow one coefficient of a ternary polynomial and its filtered
version. The carry is a polynomial of degree at most six. -/

noncomputable section
namespace WordComponents
open Polynomial
open scoped Polynomial

def Q : ℤ[X] := 1-X-X^2+2*X^3-X^4+X^5+X^6-X^7

def val (p : ℤ[X]) (x : ℝ) : ℝ := aeval x p

def Small (p : ℤ[X]) : Prop := ∀ i, -1 ≤ p.coeff i ∧ p.coeff i ≤ 1

def carry (s : Tail) : ℤ[X] :=
  C s.a + C s.b*X + C s.c*X^2 + C s.d*X^3 + C s.e*X^4 + C s.f*X^5 + C s.g*X^6

@[simp] theorem carry_zero : carry zero = 0 := by simp [zero,carry]

theorem carry_step (s : Tail) (j : ℤ) (p : ℤ[X]) :
    Q * (X*p + C j) + carry s =
      X*(Q*p + carry (push s j)) + C (s.a+j) := by
  simp only [carry,push,Q,map_add,map_sub,map_mul,map_ofNat,map_neg]
  ring

variable {p : ℤ[X]}

theorem Small.drop (h : Small p) : Small p.divX := by
  intro i
  rw [coeff_divX]
  exact h _

theorem Small.strip {c : ℤ} (h : Small (X*p + C c)) : Small p := by
  intro i
  have he := h (i+1)
  rw [coeff_add,coeff_X_mul,coeff_C] at he
  simpa using he

theorem advance {s : Tail} (h : Small (Q*p + carry s)) :
    (-1 ≤ s.a+p.coeff 0 ∧ s.a+p.coeff 0 ≤ 1) ∧
       Small (Q*p.divX + carry (push s (p.coeff 0))) := by
  have ht := carry_step s (p.coeff 0) p.divX
  rw [X_mul_divX_add] at ht
  rw [ht] at h
  exact ⟨by simpa using h 0,h.strip⟩

theorem val_step (p : ℤ[X]) (x : ℝ) :
    val p x = x * val p.divX x + (p.coeff 0 : ℝ) := by
  have h := congrArg (aeval x : ℤ[X] → ℝ) (X_mul_divX_add p)
  simpa [val] using h.symm

theorem val_bound (hp : Small p) : val p (4/5) ≤ 5 := by
  induction p using Polynomial.degree_lt_wf.induction with
  | h p ih =>
    by_cases hn : p = 0
    · simp [hn,val]
    have hc : (p.coeff 0:ℝ) ≤ 1 := by exact_mod_cast (hp 0).2
    rw [val_step]
    linarith [ih _ (degree_divX_lt hn) hp.drop]

end WordComponents
