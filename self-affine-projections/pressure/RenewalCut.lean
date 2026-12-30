import RenewalMatrix
import Mathlib.Tactic.Abel

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

variable (w : ℕ → ℕ → R) (N : ℕ)

/-- Multiplying a resolvent on each side converts a local difference
on a single piece into an endpoint difference for the whole interval. -/
theorem commute (D : Mat R N) :
    W w N * (A w N * D - D * A w N) * W w N =
      W w N * D - D * W w N := by
  calc
    _ = (W w N * A w N) * D * W w N - W w N * D * (A w N * W w N) := by
      rw [mul_sub, sub_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [right_mul, left_mul, sub_mul, one_mul, sub_mul, mul_sub, mul_one]
      abel

theorem boundary (f : Fin (N + 1) → R) (i j : Fin (N + 1)) :
    (∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
      W w N i u * (A w N u v * (f v - f u)) * W w N v j) =
          W w N i j * (f j - f i) := by
  have h := congrArg (fun M : Mat R N => M i j) (commute w N (Matrix.diagonal f))
  dsimp only at h
  rw [Matrix.mul_apply] at h
  have hd (u v : Fin (N + 1)) :
      (A w N * Matrix.diagonal f - Matrix.diagonal f * A w N) u v =
        A w N u v * (f v - f u) := by
    rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_sub, mul_comm (f u)]
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (f i),
    ← mul_sub] at h
  simp only [Matrix.mul_apply, sum_mul, hd] at h
  rw [sum_comm] at h
  exact h

/-- Decomposition by the unique piece straddling a prescribed cut. -/
theorem at_cut (i m j : Fin (N + 1)) (hi : i ≤ m) (hj : m < j) :
    W w N i j =
      ∑ u : Fin (N + 1), ∑ v : Fin (N + 1),
        if u ≤ m ∧ m < v then W w N i u * A w N u v * W w N v j else 0 := by
  let f : Fin (N + 1) → R := fun k => if m < k then 1 else 0
  have h := boundary w N f i j
  have fi : f i = 0 := if_neg (not_lt_of_ge hi)
  have fj : f j = 1 := if_pos hj
  rw [fi, fj, sub_zero, mul_one] at h
  rw [← h]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases hu : m < u
  · by_cases hv : m < v
    · simp [f, hu, hv, not_le.mpr hu]
    have h0 : A w N u v = 0 := by
      have hle : ¬ u < v := by omega
      simp [A, part, hle]
    simp [h0, not_le.mpr hu]
  · by_cases hv : m < v <;> simp [f, hu, hv, le_of_not_gt hu]

end Scan

end FlagRecovery.Pressure
