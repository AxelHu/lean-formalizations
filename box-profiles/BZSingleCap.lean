import BZCaps

/-! # One cap under a finite-branch change -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

theorem cap_slope {y z r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    y * (min y r - min z r) ≤ r * |z-y| := by
  by_cases hyz : y ≤ z
  · exact (mul_nonpos_of_nonneg_of_nonpos hy
      (sub_nonpos.mpr (min_le_min_right _ hyz))).trans
        (mul_nonneg hr (abs_nonneg _))
  rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hyz))]
  rcases le_total y r with e|e
  · rw [min_eq_left e, min_eq_left ((le_of_not_ge hyz).trans e)]
    nlinarith
  rw [min_eq_right e]
  rcases le_total z r with h|h
  · rw [min_eq_left h]
    nlinarith
  rw [min_eq_right h,sub_self,mul_zero]
  exact mul_nonneg hr (by linarith)

variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem cap_large (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {r y e : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) (hl : (Fintype.card ι:ℝ)*y ≤ r)
    (h : y ≤ avg z + e) :
    min y r ≤ avg (fun i => min (z i) r) + e := by
  by_cases H : ∀ i, z i ≤ r
  · simpa only [fun i => min_eq_left (H i)] using (min_le_left y r).trans h
  push Not at H
  obtain ⟨i,hi⟩ := H
  have hc : 0 < (Fintype.card ι:ℝ) := by positivity
  have basic := avg_single (f := fun i => min (z i) r)
    (fun i => le_min (hz i) ((mul_nonneg hc.le hy).trans hl)) i
  rw [min_eq_right hi.le] at basic
  exact (min_le_left y r).trans
    ((le_of_mul_le_mul_left (hl.trans basic) hc).trans (le_add_of_nonneg_right he))

theorem cap_step (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {r y e : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) (he : 0 ≤ e)
    (h : y ≤ avg z + e) :
    y * (min y r - avg (fun i => min (z i) r)) ≤
      y * e + small (Fintype.card ι) y r * avg (fun i => |z i-y|) := by
  unfold small
  split
  next _ =>
    have h1 := avg_mono (fun i => cap_slope hy hr (hz i))
    rw [avg_scale,avg_sub,avg_const,avg_scale] at h1
    exact h1.trans (le_add_of_nonneg_left (mul_nonneg hy he))
  next hl =>
    rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [cap_large z hz hy he (le_of_not_gt hl) h]) hy

end BoxRank
