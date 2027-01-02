import FWResidual
import Mathlib.Data.Real.Sqrt

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

lemma entry_square (c : κ → ℝ) (i : κ) : c i ^ 2 ≤ c ⬝ᵥ c := by
  rw [sq]
  exact single_le_sum (f := fun k => c k * c k)
    (fun k _ => mul_self_nonneg (c k)) (mem_univ i)

theorem cost_ranges {r : ℝ} (hr : 0 < r) (X : Matrix ι κ ℝ)
    (c : κ → ℝ) :
    (∀ i, |c i| ≤ Real.sqrt (cost X (r^2) c c)) ∧
    (∀ j, |X j ⬝ᵥ c| ≤ r * Real.sqrt (cost X (r^2) c c)) := by
  let t := cost X (r^2) c c
  have ht := cost_nonneg (sq_pos_of_pos hr) X c
  have hc : 0 ≤ c ⬝ᵥ c := sum_nonneg fun _ _ => mul_self_nonneg _
  have hx : 0 ≤ (X *ᵥ c) ⬝ᵥ (X *ᵥ c) := sum_nonneg fun _ _ => mul_self_nonneg _
  constructor
  · intro i
    have h : c i ^ 2 ≤ t :=
      (entry_square c i).trans (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) hx))
    unfold t at h
    rw [← Real.sq_sqrt ht, ← sq_abs] at h
    exact le_of_sq_le_sq h (Real.sqrt_nonneg _)
  · intro j
    have he : r^2 * t = r^2 * (c ⬝ᵥ c) + (X *ᵥ c) ⬝ᵥ (X *ᵥ c) := by
      unfold t cost
      rw [mul_add, mul_inv_cancel_left₀ (sq_pos_of_pos hr).ne']
    have h : ((X *ᵥ c) j)^2 ≤ r^2 * t := by
      rw [he]
      exact (entry_square _ j).trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg r) hc))
    change |(X *ᵥ c) j| ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hr.le (Real.sqrt_nonneg _))
    rwa [sq_abs, mul_pow, Real.sq_sqrt ht]

theorem ranges_homogeneous {r : ℝ} (hr : 0 < r) (X : Matrix ι κ ℝ) (c : κ → ℝ) {M : ℝ}
    (hc : ∀ i, |c i| ≤ M) (hv : ∀ i, |X i ⬝ᵥ c| ≤ r * M) :
    cost X (r^2) c c ≤ ((Fintype.card κ : ℝ) + Fintype.card ι) * M^2 := by
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ ∑ _i : κ, M^2 := sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) _
      _ = _ := by simp
  · rw [inv_mul_le_iff₀ (sq_pos_of_pos hr)]
    calc
      _ ≤ ∑ _i : ι, (r*M)^2 := sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
      _ = _ := by simp [mul_pow]; ring

end FiniteWhitney
