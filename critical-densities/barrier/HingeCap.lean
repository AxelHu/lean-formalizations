import HingeDrift

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

include w

theorem green_cap {L : ℝ} (hl : 0 ≤ L) (T : ℝ) (b : ℕ)
    (s : S) (hs : -(D+J) ≤ M s) :
    P.pot (green M T L) b s ≤ (b : ℝ) * hinge L (T + margin b D J) := by
  calc
    _ ≤ ∑ _k ∈ range b, hinge L (T + margin b D J) := by
      apply sum_le_sum
      intro k hk
      rw [← P.time_const (hinge L (T + margin b D J)) k s]
      refine w.time_band s k (fun t ht => hinge_mono hl ?_)
      have hk' : (k : ℝ) ≤ b := by exact_mod_cast (mem_range.mp hk).le
      unfold margin
      linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_right hk' w.J0]
    _ = _ := by simp

theorem green_budget {L T : ℝ} (hl : 0 ≤ L) (b : ℕ) (ht : 0 ≤ T + margin b D J)
    (s : S) (hs : -(D+J) ≤ M s) :
    (b : ℝ) * hinge L (T + margin b D J) - P.pot (green M T L) b s ≤
      (b : ℝ) * (2*L) * min (M s + margin b D J) (T + margin b D J) := by
  let a := margin b D J
  let C := hinge L (T+a)
  have h (k : ℕ) :
      C - P.atTime (green M T L) k s ≤ 2*L * min (M s + a) (T+a) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    apply le_min
    · have hh := w.green_support hl T (-a) k s
      rw [sub_neg_eq_add] at hh
      have hslope := mul_le_mul_of_nonneg_right
        (slope_bounds hl (T+a)).2 (w.start_nonneg b s hs)
      unfold C at ⊢
      unfold a at hh ⊢
      linarith
    · have hh := w.green_support hl T (M s) k s
      rw [sub_self, mul_zero, add_zero] at hh
      exact (sub_le_self _ ((hinge_nonneg hl (T-M s)).trans hh)).trans (hinge_le hl ht)
  have bound := sum_le_sum (s := range b) (fun k _ => h k)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at bound
  rw [← mul_assoc] at bound
  exact bound

end Walk
end FlagRecovery.Barrier
