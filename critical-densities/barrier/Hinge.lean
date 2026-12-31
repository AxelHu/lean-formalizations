import BarrierKernel

noncomputable section
namespace FlagRecovery.Barrier
open Finset

/-- Quadratic on [0,L], constant on the left and affine on the right. -/
def slope (L x : ℝ) := max 0 (min x L)
def hinge (L x : ℝ) := slope L x * (2*x - slope L x)

theorem slope_bounds {L : ℝ} (hl : 0 ≤ L) (x : ℝ) :
    0 ≤ slope L x ∧ slope L x ≤ L :=
  ⟨le_max_left _ _, max_le hl (min_le_right _ _)⟩

theorem hinge_square {L x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ L) : hinge L x = x^2 := by
  unfold hinge slope
  rw [min_eq_left hx', max_eq_right hx]
  ring

theorem hinge_minorant {L c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ L) (x : ℝ) :
    c * (2*x-c) ≤ hinge L x := by
  unfold hinge slope
  rcases le_total x 0 with h|h
  · rw [max_eq_left ((min_le_left x L).trans h), zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
  rw [max_eq_right (le_min h (hc.trans hc'))]
  rcases le_total x L with h'|h'
  · rw [min_eq_left h']
    linarith [sq_nonneg (x-c)]
  rw [min_eq_right h']
  linarith [mul_nonneg (sub_nonneg.mpr hc') (show 0 ≤ 2*x-c-L by linarith)]

theorem hinge_tangent {L : ℝ} (hl : 0 ≤ L) (x y : ℝ) :
    hinge L x + 2*slope L x * (y-x) ≤ hinge L y := by
  obtain ⟨h,h'⟩ := slope_bounds hl x
  have t := hinge_minorant h h' y
  unfold hinge at *
  linarith

theorem hinge_nonneg {L : ℝ} (hl : 0 ≤ L) (x : ℝ) : 0 ≤ hinge L x := by
  simpa only [zero_mul] using hinge_minorant (le_refl (0:ℝ)) hl x

theorem hinge_mono {L : ℝ} (hl : 0 ≤ L) : Monotone (hinge L) := by
  intro x y h
  have a := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (slope_bounds hl x).1) (sub_nonneg.mpr h)
  exact (le_add_of_nonneg_right a).trans (hinge_tangent hl x y)

theorem hinge_le {L x : ℝ} (hl : 0 ≤ L) (hx : 0 ≤ x) : hinge L x ≤ 2*L*x := by
  unfold hinge
  linarith [sq_nonneg (slope L x), mul_le_mul_of_nonneg_right (slope_bounds hl x).2 hx]
end FlagRecovery.Barrier
