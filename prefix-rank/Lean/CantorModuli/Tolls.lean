module
public import CantorModuli.Curvature

/-!
# Two-sided finite estimates

The reciprocal rates retain all arithmetic information. Each
inequality holds at every horizon without an asymptotic assumption.
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

def clockSum (R : ℕ) : ℚ := ∑ j ∈ range R, (j+1:ℚ) / d.rate (j+1)
def waitSum (R : ℕ) : ℚ := ∑ j ∈ range R, 1 / d.rate (j+1)

theorem through (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (t : ℕ) {j : ℕ} (hj : j+1 < d.dst) :
    ∑ s ∈ range t, d.bend s j = (1-d.profile t (j+1)) / d.rate (j+1) := by
  rw [eq_div_iff (d.rate_pos cop (Nat.succ_pos _) hj).ne',mul_comm,d.balance hd]

theorem clock_bound (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (t : ℕ) {R : ℕ} (hr : R < d.dst) :
    (1-d.profile t R) * d.clockSum R ≤ t := by
  rw [clockSum,mul_sum]
  calc
    _ ≤ ∑ j ∈ range R, ∑ s ∈ range t, (j+1:ℚ) * d.bend s j := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [← mul_sum,d.through hd cop t (show j+1 < d.dst by omega),
        ← mul_div_assoc,← mul_div_assoc,mul_comm (1-d.profile t R)]
      apply div_le_div_of_nonneg_right _ (d.rate_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (d.profile_mono t hj') _) (by positivity)
    _ ≤ _ := by
      rw [sum_comm]
      simpa using (sum_le_sum (s := range t) fun s _ => d.paid s R)

theorem wait_slope (s R : ℕ) :
    slope (d.profile s) R ≤ 1 / (R+1:ℚ) := by
  apply (le_div_iff₀ (by positivity : (0:ℚ) < R+1)).mpr
  have h := d.slope_cap s R
  unfold slope at *
  linarith only [h,d.profile_le s (R+1)]

theorem wait_upper (hd : d.dst < d.src) (cop : d.dst.Coprime d.src)
    (t L : ℕ) {R : ℕ} (hr : R < d.dst) :
    (t:ℚ) * d.profile t L ≤ (L:ℚ) * (t / (R+1:ℚ) + d.waitSum R) := by
  have h₀ : ∑ s ∈ range t, slope (d.profile s) 0 ≤ (t:ℚ)/(R+1:ℚ) + d.waitSum R := by
    have h₁ : ∑ s ∈ range t, slope (d.profile s) R ≤ (t:ℚ)/(R+1:ℚ) := by
      simpa [div_eq_mul_inv] using (sum_le_sum (s := range t) fun s _ => d.wait_slope s R)
    have h₂ : ∑ s ∈ range t, ∑ j ∈ range R, d.bend s j ≤ d.waitSum R := by
      rw [sum_comm,waitSum]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      rw [d.through hd cop t (show j+1 < d.dst by omega)]
      exact div_le_div_of_nonneg_right (sub_le_self _ (d.profile_nn _ _)) (d.rate_nonneg _)
    simp_rw [d.unweighted] at h₂
    rw [sum_sub_distrib] at h₂
    linarith only [h₁,h₂]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg _))
  rw [mul_sum]
  have h : ∑ _s ∈ range t, d.profile t L ≤
      ∑ s ∈ range t, (L:ℚ)*slope (d.profile s) 0 := by
    apply sum_le_sum
    intro s hs
    exact (d.no_increase hd L (mem_range.mp hs).le).trans (d.slope_below s L)
  simpa using h

end CantorModuli.Rule
