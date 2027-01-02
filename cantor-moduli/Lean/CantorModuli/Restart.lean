module
public import CantorModuli.Shift

/-!
# Restart the curvature bound partway through the time interval

Replacing the original payoff by the remaining profile removes a
spurious large unweighted sum of reciprocal jump rates.
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

theorem through_from (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (u v : ℕ) {j : ℕ} (hj : j+1 < d.dst) :
    ∑ s ∈ range v, d.bend (u+s) j =
      (d.profile u (j+1)-d.profile (u+v) (j+1)) / d.rate (j+1) := by
  have h := d.through hd cop (u+v) hj
  rw [sum_range_add,d.through hd cop u hj] at h
  rw [eq_sub_of_add_eq' h,← sub_div]
  congr 1
  ring

theorem restart (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (u v L : ℕ) {r : ℕ} (hr : r < d.dst)
    {A : ℚ} (h : ∀ j, 0 < j → j ≤ r → d.profile u j ≤ A*j) :
    (v:ℚ) * d.profile (u+v) L ≤ (L:ℚ) * (v / (r+1:ℚ) + A * d.clockSum r) := by
  have hz : ∑ s ∈ range v, slope (d.profile (u+s)) 0 ≤
      (v:ℚ) / (r+1:ℚ) + A * d.clockSum r := by
    have hh : ∑ s ∈ range v, slope (d.profile (u+s)) r ≤ (v:ℚ) / (r+1:ℚ) := by
      simpa [div_eq_mul_inv] using
        (sum_le_sum (s := range v) fun s _ => d.wait_slope (u+s) r)
    have he : ∑ s ∈ range v, ∑ j ∈ range r, d.bend (u+s) j ≤ A * d.clockSum r := by
      rw [sum_comm,clockSum,mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [d.through_from hd cop u v (show j+1 < d.dst by omega), ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (d.rate_nonneg _)
      apply (sub_le_self _ (d.profile_nn _ _)).trans
      simpa using h (j+1) (Nat.succ_pos _) hj'
    simp_rw [d.unweighted] at he
    rw [sum_sub_distrib] at he
    linarith only [hh,he]
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _))
  rw [mul_sum]
  have hv : ∑ _s ∈ range v, d.profile (u+v) L ≤
      ∑ s ∈ range v, (L:ℚ)*slope (d.profile (u+s)) 0 := by
    apply sum_le_sum
    intro s hs
    exact (d.no_increase hd L (Nat.add_le_add_left (mem_range.mp hs).le u)).trans
      (d.slope_below (u+s) L)
  simpa using hv

end CantorModuli.Rule
