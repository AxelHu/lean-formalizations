import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Relative isometries, conserved quadratics and a quantitative Hessian test. -/

noncomputable section

namespace CommonInput

namespace Rigid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def test (S : E →ₗ[ℝ] E) (a b y z : E) : ℝ :=
  ‖S (b + z) - a‖ ^ 2 - ‖S y - a‖ ^ 2

/-- An affine isometry in the relative class preserves each of
the quadratic functions supplied by the linear system. -/
theorem conserved (R : E ≃ₗᵢ[ℝ] E) (S : E →ₗ[ℝ] E) (d a y : E)
    (comm : ∀ z, S (R z) = R (S z)) (shift : S d = a - R a) :
    ‖S (R y + d) - a‖ ^ 2 = ‖S y - a‖ ^ 2 := by
  have e : S (R y + d) - a = R (S y - a) := by
    rw [map_add, comm, shift, map_sub]
    abel
  rw [e, R.norm_map]

/-- When b+z approximates the relative image, the error scales
with the norm of the row and with the two tested lengths. -/
theorem test_of_close (R : E ≃ₗᵢ[ℝ] E) (S : E →ₗ[ℝ] E) (d a b y z : E)
    (comm : ∀ t, S (R t) = R (S t)) (shift : S d = a - R a)
    {L η : ℝ} (bound : ‖S (b + z) - a‖ + ‖S (R y + d) - a‖ ≤ L)
    (near : ‖S (b + z - (R y + d))‖ ≤ η) :
    |test S a b y z| ≤ η * L := by
  unfold test
  rw [← conserved R S d a y comm shift, sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := abs_norm_sub_norm_le (S (b + z) - a) (S (R y + d) - a)
  rw [sub_sub_sub_cancel_right, ← map_sub] at h
  rw [mul_comm _ |‖S (b + z) - a‖ - ‖S (R y + d) - a‖|]
  exact mul_le_mul (h.trans near) bound (by positivity) ((abs_nonneg _).trans (h.trans near))

theorem second_difference (S : E →ₗ[ℝ] E) (a b y z : E) :
    test S a b y z + test S a b y (-z) - 2 * test S a b y 0 = 2 * ‖S z‖ ^ 2 := by
  have plus : S (b + z) - a = S b - a + S z := by rw [map_add]; abel
  have minus : S (b + -z) - a = S b - a - S z := by rw [map_add, map_neg]; abel
  unfold test
  rw [plus, minus, add_zero]
  linarith [parallelogram_law_with_norm ℝ (S b - a) (S z)]

theorem small_row (S : E →ₗ[ℝ] E) (a b y z : E) {u : ℝ} (hu : 0 ≤ u)
    (plus : |test S a b y z| ≤ u ^ 2 / 2)
    (minus : |test S a b y (-z)| ≤ u ^ 2 / 2)
    (zero : |test S a b y 0| ≤ u ^ 2 / 2) : ‖S z‖ ≤ u := by
  have sq : ‖S z‖ ^ 2 ≤ u ^ 2 := by
    linarith [(abs_le.mp plus).2, (abs_le.mp minus).2, (abs_le.mp zero).1,
      second_difference S a b y z]
  exact le_of_sq_le_sq sq hu

end Rigid

end CommonInput
