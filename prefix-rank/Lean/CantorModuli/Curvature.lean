module
public import CantorModuli.Heat

/-!
# Conservation and the curvature budget
-/

@[expose] public section
namespace CantorModuli.Rule
open Finset
variable (d : Rule)

@[simp] theorem profile_zero (t : ℕ) : d.profile t 0 = 0 := best_zero _

theorem profile_mono (t : ℕ) : Monotone (d.profile t) := best_mono _

theorem profile_le (t j : ℕ) : d.profile t j ≤ 1 := best_le_one _ _

theorem profile_nn (t j : ℕ) : 0 ≤ d.profile t j := best_nonneg _ _

theorem graph (t : ℕ) : Concave (d.profile t) := best_concave occupied_concave _

theorem slope_nn (t j : ℕ) : 0 ≤ slope (d.profile t) j :=
  sub_nonneg.mpr (d.profile_mono t (Nat.le_succ _))

theorem slope_cap (t j : ℕ) :
    (j:ℚ) * slope (d.profile t) j ≤ d.profile t j := by
  have h := (d.graph t).adjacent j 0
  rw [d.profile_zero,Nat.cast_zero,zero_sub,neg_mul] at h
  linarith only [h]

theorem slope_below (t j : ℕ) :
    d.profile t j ≤ (j:ℚ)*slope (d.profile t) 0 := by
  simpa using (d.graph t).adjacent 0 j

theorem chord (t : ℕ) {j k : ℕ} (h : j ≤ k) :
    (j:ℚ) * d.profile t k ≤ (k:ℚ) * d.profile t j := by
  have hz : (0:ℚ) ≤ (k:ℚ) - j := sub_nonneg.mpr (by exact_mod_cast h)
  have ha := mul_le_mul_of_nonneg_left ((d.graph t).adjacent j k)
    (Nat.cast_nonneg j : (0:ℚ) ≤ j)
  have hb := mul_le_mul_of_nonneg_left (d.slope_cap t j) hz
  linarith only [ha,hb]

def bend (s j : ℕ) := slope (d.profile s) j - slope (d.profile s) (j+1)

theorem bend_nn (s j : ℕ) : 0 ≤ d.bend s j := by
  have h := (d.graph s).adjacent j (j+1+1)
  simp only [Nat.cast_succ] at h
  unfold bend slope
  unfold slope at h
  linarith only [h]

theorem no_increase (hd : d.dst < d.src) (j : ℕ) :
    Antitone (fun s => d.profile s j) := by
  apply antitone_nat_of_succ_le
  intro s
  cases j with
  | zero => simp
  | succ j =>
    apply sub_nonneg.mp
    rw [d.evolution hd]
    exact mul_nonneg (d.rate_nonneg _) (d.bend_nn _ _)

theorem balance (hd : d.dst < d.src) (t j : ℕ) :
    d.rate (j+1) * ∑ s ∈ range t, d.bend s j = 1 - d.profile t (j+1) := by
  have he : d.profile 0 (j+1) = 1 := by simp [profile,cycles,best,occupied]
  rw [mul_sum,← he,← sum_range_sub' (fun s => d.profile s (j+1))]
  exact sum_congr rfl fun s _ => (d.evolution hd s j).symm

theorem budget (s R : ℕ) :
    ∑ j ∈ range R, (j+1:ℚ)*d.bend s j =
      d.profile s R - R * slope (d.profile s) R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih,Nat.cast_succ]
    unfold bend slope
    ring

theorem paid (s R : ℕ) :
    ∑ j ∈ range R, (j+1:ℚ)*d.bend s j ≤ 1 := by
  rw [d.budget]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (d.slope_nn _ _))).trans
    (d.profile_le _ _)

theorem unweighted (s R : ℕ) :
    ∑ j ∈ range R, d.bend s j = slope (d.profile s) 0 - slope (d.profile s) R :=
  sum_range_sub' (slope (d.profile s)) R

end CantorModuli.Rule
