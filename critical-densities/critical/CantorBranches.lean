import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The two rational affine contractions of the critical-gauge example.
The norm is the sup norm. The wide cone is a condition on increments.
-/
noncomputable section
namespace Critical.Cantor

abbrev Point := Fin 3 → ℝ

def drift (x : Point) : ℝ := (3/5000005) * (x 0 + 5*x 1 + 5*x 2)

def left (x : Point) : Point := ![(3/5)*x 0, x 1/2, (45/101)*x 2]

def right (x : Point) : Point :=
  ![(3/5)*x 0 + 5*drift x + 1, x 1/2 + drift x + 1, (45/101)*x 2 + drift x + 1]

def endPoint : Point :=
  ![140006530/55998997, 111999440/55998997, 100999495/55998997]

@[simp] theorem third (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl

theorem left_zero : left 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [left]

theorem right_end : right endPoint = endPoint := by
  ext i
  fin_cases i <;> norm_num [right, endPoint, drift]

def Forward (x y : Point) : Prop :=
  x 0 < y 0 ∧ |y 1 - x 1| ≤ 10*(y 0-x 0) ∧ |y 2-x 2| ≤ 10*(y 0-x 0)

theorem overlaps :
    Forward 0 (right 0) ∧ Forward (right 0) (left endPoint) ∧
      Forward (left endPoint) endPoint := by
  norm_num [Forward, left, right, drift, endPoint, abs_le]

theorem left_forward {x y : Point} (h : Forward x y) : Forward (left x) (left y) := by
  simp only [Forward, abs_le] at h
  rcases h with ⟨a, b, c⟩
  norm_num [Forward, left, abs_le]
  repeat' apply And.intro
  all_goals linarith

theorem right_forward {x y : Point} (h : Forward x y) : Forward (right x) (right y) := by
  simp only [Forward, abs_le] at h
  rcases h with ⟨a, b, c⟩
  norm_num [Forward, right, drift, abs_le]
  repeat' apply And.intro
  all_goals linarith

theorem coord (x y : Point) (i : Fin 3) :
    -dist x y ≤ x i - y i ∧ x i - y i ≤ dist x y := by
  have h := dist_le_pi_dist x y i
  rwa [Real.dist_eq, abs_le] at h

theorem left_dist (x y : Point) : dist (left x) (left y) ≤ (61/100)*dist x y := by
  rw [dist_pi_le_iff']
  intro i
  have h₀ := coord x y 0
  have h₁ := coord x y 1
  have h₂ := coord x y 2
  fin_cases i <;> norm_num [left, Real.dist_eq, abs_le] <;> constructor <;> linarith

theorem right_dist (x y : Point) : dist (right x) (right y) ≤ (61/100)*dist x y := by
  rw [dist_pi_le_iff']
  intro i
  have h₀ := coord x y 0
  have h₁ := coord x y 1
  have h₂ := coord x y 2
  fin_cases i <;> norm_num [right, drift, Real.dist_eq, abs_le] <;>
    constructor <;> linarith

end Critical.Cantor
