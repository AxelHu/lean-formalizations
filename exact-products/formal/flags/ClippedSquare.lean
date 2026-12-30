import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A quadratic potential with linear tails. The one-step estimate is global,
so a fourth moment can be used without stopping the walk at a large jump.
-/

noncomputable section
namespace FlagRecovery.Occupation

def clip (R x : ℝ) := max (-(2*R)) (min (2*R) x)

def trial (x u : ℝ) := 2*x*u - u^2

def cost (R x : ℝ) := trial x (clip R x)

variable {R x y u : ℝ}

theorem clipped (pos : 0 ≤ R) (x : ℝ) : |clip R x| ≤ 2*R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem at_center (h : |x| ≤ 2*R) : clip R x = x := by
  obtain ⟨l,r⟩ := abs_le.mp h
  unfold clip
  rw [min_eq_right r, max_eq_right l]

theorem best (x : ℝ) (hu : |u| ≤ 2*R) : trial x u ≤ cost R x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  unfold cost trial
  by_cases a : x ≤ -(2*R)
  · rw [show clip R x = -(2*R) from max_eq_left ((min_le_right _ _).trans a)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hl),
      sq_nonneg (u - -(2*R))]
  by_cases b : 2*R ≤ x
  · unfold clip
    rw [min_eq_left b, max_eq_right (hl.trans hr)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hr),
      sq_nonneg (u - 2*R)]
  rw [at_center (abs_le.mpr ⟨(not_le.mp a).le, (not_le.mp b).le⟩)]
  nlinarith only [sq_nonneg (u-x)]

theorem positive (pos : 0 ≤ R) (x : ℝ) : 0 ≤ cost R x := by
  simpa [trial] using best x (u := 0) (R := R) (by rw [abs_zero]; linarith)

theorem linear (pos : 0 ≤ R) (x : ℝ) : cost R x ≤ (4*R)*|x| := by
  have h := mul_le_mul_of_nonneg_left (clipped pos x) (abs_nonneg x)
  have t := le_abs_self (x*clip R x)
  rw [abs_mul] at t
  unfold cost trial
  nlinarith only [h, t, sq_nonneg (clip R x)]

theorem tangent (pos : 0 ≤ R) (x y : ℝ) :
    0 ≤ cost R (x+y) - cost R x - 2*clip R x*y := by
  have h := best (x+y) (clipped pos x)
  unfold cost trial at *
  linarith

theorem jump (pos : 0 ≤ R) (inside : |x| ≤ R) (y : ℝ) :
    R^2 * y^2 - y^4 ≤ R^2 * (cost R (x+y) - cost R x - 2*clip R x*y) := by
  by_cases h : |y| ≤ R
  · have h₁ : |x+y| ≤ 2*R := (abs_add_le _ _).trans (by linarith)
    have h₂ : |x| ≤ 2*R := by linarith
    unfold cost trial
    rw [at_center h₁, at_center h₂]
    nlinarith only [sq_nonneg (y^2)]
  · have hy : R^2 ≤ y^2 := by
      have a := mul_self_le_mul_self pos (not_le.mp h).le
      simpa [← sq, sq_abs] using a
    have b := mul_nonneg (sq_nonneg R) (tangent pos x y)
    nlinarith only [b, mul_le_mul_of_nonneg_right hy (sq_nonneg y)]

end FlagRecovery.Occupation
