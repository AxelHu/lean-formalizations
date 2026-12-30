module
public import CommutingLifts.LieProportionsDivided

/-!
# Gap coordinates, gradients on pairs and the additive cocycle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Gaps

variable {R : Type*} [CommRing R]

/-- Coordinates of a point vector, numbered from zero. -/
def points (n : ℕ) (b : ℕ → R) (x y : R) :=
  ∑ i ∈ range n, b i * (x^i * y^(n-1-i))

/-- Replace the point coefficients by pairwise differences. -/
def gradient (n : ℕ) (b : ℕ → R) (x y z : R) :=
  ∑ j ∈ range n, (∑ i ∈ range j, (b j - b i) * (x^i * y^(j-1-i))) * z^(n-1-j)

theorem points_succ (n : ℕ) (b : ℕ → R) (x y : R) :
    points (n+1) b x y = points n b x y * y + b n * x^n := by
  rw [points, points, sum_range_succ, sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-1-i=n-1-i+1 by omega, pow_succ]
    ring
  · simp

theorem gradient_succ (n : ℕ) (b : ℕ → R) (x y z : R) :
    gradient (n+1) b x y z = gradient n b x y z * z +
      (b n * ∑ i ∈ range n, x^i * y^(n-1-i)) - points n b x y := by
  rw [gradient, gradient, sum_range_succ, add_sub_assoc]
  conv_rhs => lhs; rw [sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [show n+1-1-i=n-1-i+1 by omega, pow_succ, mul_assoc]
  · simp [sub_mul, sum_sub_distrib, mul_sum, points]

theorem identity (n : ℕ) (b : ℕ → R) (x y z : R) :
    (x-y)*(y-z)*gradient n b x y z =
      (x-z)*points n b x z - (x-y)*points n b x y - (y-z)*points n b y z := by
  induction n with
  | zero => simp [gradient, points]
  | succ n ih =>
    rw [gradient_succ, points_succ, points_succ, points_succ]
    linear_combination z * ih + b n * (y-z) * geom_sum₂_mul x y n

/-- The additive two-cocycle equation in three independent variables. -/
def Additive (K : R → R → R) : Prop :=
  ∀ u v w, K u v + K (u+v) w = K v w + K u (v+w)

theorem from_gap {G K : R → R → R}
    (h : ∀ x y z, K (x-y) (y-z) = G x z - G x y - G y z) : Additive K := by
  intro u v w
  have h₁ := h (u+v+w) (v+w) w
  have h₂ := h (u+v+w) w 0
  have h₃ := h (v+w) w 0
  have h₄ := h (u+v+w) (v+w) 0
  rw [show u+v+w-(v+w)=u by ring, add_sub_cancel_right] at h₁
  rw [add_sub_cancel_right, sub_zero] at h₂ h₃
  rw [show u+v+w-(v+w)=u by ring, sub_zero] at h₄
  rw [h₁,h₂,h₃,h₄]
  ring

theorem Additive.to_gap {K : R → R → R} (h : Additive K) (x y z : R) :
    K (x-y) (y-z) = - K (x-z) z - (- K (x-y) y) - (- K (y-z) z) := by
  have hu := h (x-y) (y-z) z
  rw [sub_add_sub_cancel, sub_add_cancel] at hu
  linear_combination hu

theorem obstruction {n : ℕ} {b : ℕ → R} {K : R → R → R}
    (h : ∀ x y z, K (x-y) (y-z) = (x-y)*(y-z)*gradient n b x y z) :
    Additive K :=
  from_gap (G := fun x y => (x-y)*points n b x y) fun x y z =>
    (h x y z).trans (identity n b x y z)

end Gaps

end LieProportions

end
end CommutingLifts
