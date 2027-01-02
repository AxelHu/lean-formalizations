import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Matrix Finset
namespace FiniteWhitney
open Real
variable {X : Type*} [MetricSpace X]

/-- The log-distance truncated at depth t, including its diagonal value. -/
def depth (t : ℝ) (x y : X) : ℝ :=
  -Real.log (max (Real.exp (-t)) (dist x y))

lemma depth_le (t : ℝ) (x y : X) : depth t x y ≤ t := by
  have h := Real.log_le_log (Real.exp_pos (-t))
    (le_max_left (Real.exp (-t)) (dist x y))
  rw [Real.log_exp] at h
  exact neg_le.mp h

lemma depth_min {t : ℝ} (ht : 1 ≤ t) {x y : X}
    (hd : dist x y ≤ Real.exp (-1)) : 1 ≤ depth t x y := by
  have h := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ (dist x y)))
    (max_le (Real.exp_le_exp.mpr (neg_le_neg ht)) hd)
  rw [Real.log_exp] at h
  unfold depth
  linarith

lemma depth_mono {t u : ℝ} (h : t ≤ u) (x y : X) :
    depth t x y ≤ depth u x y := by
  apply neg_le_neg
  exact Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _))
    (max_le_max (exp_le_exp.mpr (neg_le_neg h)) le_rfl)

lemma depth_nearer (u : ℝ) {x y b : X} (h : dist b y ≤ dist x y) :
    depth u x y ≤ depth u x b + 1 := by
  have he : max (exp (-u)) (dist x b) ≤ 2 * max (exp (-u)) (dist x y) := by
    apply max_le
    · linarith [le_max_left (exp (-u)) (dist x y), exp_pos (-u)]
    · linarith [dist_triangle x y b, dist_comm y b, le_max_right (exp (-u)) (dist x y)]
  have h₀ := Real.log_le_log ((exp_pos _).trans_le (le_max_left _ _)) he
  rw [Real.log_mul (by norm_num)
    ((exp_pos _).trans_le (le_max_left _ _)).ne'] at h₀
  unfold depth
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma depth_three (t u : ℝ) (a b y : X) :
    min (depth t a b) (depth u b y) ≤ depth t a y + 1 := by
  by_cases h₀ : dist a y ≤ exp (-t)
  · apply (min_le_left _ _).trans
    have he : depth t a y = t := by simp [depth, max_eq_left h₀]
    rw [he]
    linarith [depth_le t a b]
  rcases le_total (dist b y) (dist a b) with h | h
  · exact (min_le_left _ _).trans (depth_nearer t (b := y) (by rwa [dist_comm y b]))
  · have h₁ := depth_nearer u (x := y) (y := b) (b := a)
        (show dist a b ≤ dist y b by rwa [dist_comm y b])
    rw [show depth u y b = depth u b y by simp [depth, dist_comm y b],
        show depth u y a = depth u a y by simp [depth, dist_comm y a]] at h₁
    have hf : depth u a y ≤ depth t a y := by
      unfold depth
      rw [max_eq_right (le_of_not_ge h₀)]
      apply neg_le_neg
      exact Real.log_le_log ((exp_pos _).trans (lt_of_not_ge h₀)) (le_max_right _ _)
    exact (min_le_right _ _).trans (h₁.trans (by linarith))

end FiniteWhitney
