import TSLast
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace ThinSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ramp (a t : ℝ) := max (t - a) 0

lemma ramp_lipschitz (a x y : ℝ) : |ramp a x - ramp a y| ≤ |x - y| := by
  unfold ramp
  rw [abs_le]
  have hh := le_abs_self (x-y)
  have hl := neg_le_abs (x-y)
  have hu : max (x-a) 0 ≤ |x-y| + max (y-a) 0 := by
    apply max_le
    · linarith [le_max_left (y-a) (0:ℝ)]
    · exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  have hv : max (y-a) 0 ≤ |x-y| + max (x-a) 0 := by
    apply max_le
    · linarith [le_max_left (x-a) (0:ℝ)]
    · exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  constructor <;> linarith

/-- Sum of a coordinatewise change of variables. -/
def readSum (c : ℝ) (f : ℝ → ℝ) (x : ι → ℝ) := ∑ i, (x i + c * f (x i))

/-- Both selected coordinates stay on their own sides. There is no
    separation condition on the unselected coordinates. -/
def RampStep (a τ s : ℝ) (l h : ι) (u v : ι → ℝ) : Prop :=
  l ≠ h ∧ u l ≤ a ∧ v l ≤ a ∧ a ≤ u h ∧ a ≤ v h ∧
  v l - u l = (1 + τ) * s ∧ v h - u h = -τ * s ∧
  ∀ j, j ≠ l → j ≠ h → v j = u j

theorem RampStep.identity {a τ s : ℝ} {l h : ι} {u v : ι → ℝ}
    (step : RampStep a τ s l h u v) (c : ℝ) :
    readSum c (ramp a) v - readSum c (ramp a) u = (1 - c * τ) * s := by
  obtain ⟨hne, hul, hvl, huh, hvh, hleft, hright, hrest⟩ := step
  have hi : h ∈ univ.erase l := mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩
  unfold readSum
  rw [← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ l), sum_eq_single_of_mem h hi]
  · simp only [ramp, max_eq_right (sub_nonpos.mpr hvl), max_eq_right (sub_nonpos.mpr hul),
      max_eq_left (sub_nonneg.mpr hvh), max_eq_left (sub_nonneg.mpr huh)]
    linarith [congrArg (fun x : ℝ => c*x) hright]
  · intro j hj hjh
    rw [hrest j (mem_erase.mp hj).1 hjh, sub_self]

end ThinSums
