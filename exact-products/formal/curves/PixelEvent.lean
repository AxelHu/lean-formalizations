import GoalSpacing
import CurveArea
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! The event is a visit to an actual half-open unit square.
The parameter is restricted to [1/2,2]. -/

def Half (x : ℝ) := x ∈ Ico (-(1/2:ℝ)) (1/2)

def visit (n : ℕ) (p q : Pixel) (s : ℝ) :=
  Half ((p.1:ℝ) + units n*s - q.1) ∧
  Half ((p.2:ℝ) + units n*s^2 - q.2)

def accepts (n : ℕ) (T : Finset Pixel) (p : Pixel) : Set ℝ :=
  {s | s ∈ Icc (1/2:ℝ) 2 ∧ ∃ q ∈ T, visit n p q s}

def duration (n : ℕ) (P T : Finset Pixel) :=
  ∑ p ∈ P, clock.real (accepts n T p)

theorem duration_pos (n : ℕ) (P T : Finset Pixel) :
    0 ≤ duration n P T := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)

theorem accepts_meas (n : ℕ) (T : Finset Pixel) (p : Pixel) :
    MeasurableSet (accepts n T p) := by
  have eq : accepts n T p = Icc (1/2:ℝ) 2 ∩ (⋃ q ∈ T, {s | visit n p q s}) := by
    ext s
    simp [accepts]
  rw [eq]
  apply measurableSet_Icc.inter
  apply Finset.measurableSet_biUnion
  intro q _
  exact ((show Continuous fun s : ℝ => (p.1:ℝ) + units n*s - q.1 by fun_prop).measurable
      measurableSet_Ico).inter
    ((show Continuous fun s : ℝ => (p.2:ℝ) + units n*s^2 - q.2 by fun_prop).measurable
      measurableSet_Ico)

theorem half_abs {x : ℝ} (h : Half x) : |x| ≤ 1/2 :=
  abs_le.mpr ⟨h.1,h.2.le⟩

theorem unique_coordinate {a b : ℤ} {u v : ℝ}
    (l : Half (a + u - v)) (r : Half (b + u - v)) : a = b := by
  have lo : (a:ℝ) < b + 1 := by linarith [l.2,r.1]
  have hi : (b:ℝ) < a + 1 := by linarith [r.2,l.1]
  have p : a < b+1 := by exact_mod_cast lo
  have q : b < a+1 := by exact_mod_cast hi
  omega

theorem unique_input {n : ℕ} {s : ℝ} {p p' q : Pixel}
    (a : visit n p q s) (b : visit n p' q s) : p=p' :=
  Prod.ext (unique_coordinate a.1 b.1) (unique_coordinate a.2 b.2)

theorem unique_output {n : ℕ} {s : ℝ} {p q q' : Pixel}
    (a : visit n p q s) (b : visit n p q' s) : q=q' := by
  have c {x y : ℤ} {z : ℝ} (l : Half (z-x)) (r : Half (z-y)) : x=y := by
    have lo : (x:ℝ) < y + 1 := by linarith [l.1,r.2]
    have hi : (y:ℝ) < x + 1 := by linarith [r.1,l.2]
    have p : x < y+1 := by exact_mod_cast lo
    have q : y < x+1 := by exact_mod_cast hi
    omega
  exact Prod.ext (c a.1 b.1) (c a.2 b.2)

theorem goal_inj (n : ℕ) : Function.Injective (goal n) := by
  intro i j h
  have e : X n i = X n j := congrArg Prod.fst h
  unfold X at e
  omega

theorem source_row {n i j i' j' : ℕ} (h : source n j i = source n j' i') : j = j' := by
  have e : 16*(j:ℤ) = 16*j' := congrArg Prod.fst h
  omega

end FlagRecovery.Curve.Grid
