import HingeValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite jump laws. A state is the mean of the law of the
next position, and the variance is the second moment of the jump. -/

noncomputable section
namespace FlagRecovery.Hinge
open Finset

def avg (S : Finset ℝ) (p f : ℝ → ℝ) := ∑ y ∈ S, p y * f y

structure Law (S : Finset ℝ) (p : ℝ → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 ≤ p x
  total : ∑ y ∈ S, p y = 1

def sq (x : ℝ) := x^2
def cut (h s : ℝ) := max (h-s) 0
def payoff (S : Finset ℝ) (p g : ℝ → ℝ) := avg S p (fun y => g (sq y))
def spread (S : Finset ℝ) (p : ℝ → ℝ) := avg S p sq - (avg S p id)^2

variable {S : Finset ℝ} {p : ℝ → ℝ}

theorem avg_add (S : Finset ℝ) (p f g : ℝ → ℝ) :
    avg S p (fun y => f y + g y) = avg S p f + avg S p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (S : Finset ℝ) (p f g : ℝ → ℝ) :
    avg S p (fun y => f y - g y) = avg S p f - avg S p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (S : Finset ℝ) (p : ℝ → ℝ) (a : ℝ) (f : ℝ → ℝ) :
    avg S p (fun y => a*f y) = a * avg S p f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

theorem avg_scale (S : Finset ℝ) (p f : ℝ → ℝ) (a : ℝ) :
    avg S p (fun y => f y*a) = avg S p f * a := by
  simp only [avg, Finset.sum_mul, mul_assoc]

theorem avg_shift (S : Finset ℝ) (p u f : ℝ → ℝ) (t : ℝ) :
    avg S (fun y => p y + t*u y) f = avg S p f + t * avg S u f := by
  simp only [avg, add_mul, mul_assoc, sum_add_distrib, Finset.mul_sum]

namespace Law
variable (law : Law S p)
include law

theorem mono {f g : ℝ → ℝ} (le : ∀ y ∈ S, f y ≤ g y) : avg S p f ≤ avg S p g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le i hi) (law.pos i hi)

theorem const (a : ℝ) : avg S p (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul,law.total,one_mul]

theorem spread_nonneg : 0 ≤ spread S p := by
  let x := avg S p id
  have d := law.mono (f := fun y => 2*x*id y-x^2) (g := sq)
    (fun y _ => by dsimp only [id,sq]; linarith only [sq_nonneg (y-x)])
  rw [avg_sub,avg_mul,law.const] at d
  unfold spread
  unfold x at d
  linarith only [d]

theorem with_mean (a b : ℝ) :
    avg S p (fun y => a*sq y+b) = a*((avg S p id)^2+spread S p)+b := by
  rw [avg_add, avg_mul,law.const,spread]
  ring

theorem transform (g : ℝ → ℝ) (a b k h : ℝ)
    (eq : ∀ y ∈ S, p y ≠ 0 → g (sq y) = a*sq y+b+k*cut h (sq y)) :
    payoff S p g = a*((avg S p id)^2+spread S p)+b+k*payoff S p (cut h) := by
  rw [← law.with_mean, payoff,payoff,← avg_mul, ← avg_add]
  unfold avg
  refine sum_congr rfl ?_
  intro y hy
  by_cases e : p y = 0
  · rw [e,zero_mul,zero_mul]
  exact congrArg (fun t => p y*t) (eq y hy e)

end Law

theorem singleton (x : ℝ) :
    Law {x} (fun _ => 1) ∧ avg {x} (fun _ => 1) id = x ∧
    avg {x} (fun _ => 1) sq = x^2 ∧ spread {x} (fun _ => 1) = 0 := by
  refine ⟨⟨fun _ _ => zero_le_one,by simp⟩,?_⟩
  simp [avg,spread,sq]

end FlagRecovery.Hinge
