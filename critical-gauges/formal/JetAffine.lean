import JetGap
import ReadingQuadratic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-! Elementary affine facts used by the smooth nonflat extension.
Q is a convex compact invariant ball containing the attractor. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

def Q : Set Point := closedBall 0 3

theorem compact_Q : IsCompact Q := isCompact_closedBall _ _
theorem zero_Q : (0:Point) ∈ Q := mem_closedBall_self (by norm_num)
theorem convex_Q : Convex ℝ Q := convex_closedBall _ _

theorem kQ {K : Set Point} (k : Attractor K) : K ⊆ Q :=
  fun x hx => mem_closedBall.mpr (k.bounded x hx)

theorem coord3 (x : Point) (a : ℝ) (h : 0 ≤ a)
    (hx : |x 0| ≤ a) (hy : |x 1| ≤ a) (hz : |x 2| ≤ a) : ‖x‖ ≤ a := by
  rw [pi_norm_le_iff_of_nonneg h]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hx
  · exact hy
  exact hz

theorem branch_Q (i : Bool) : MapsTo (branch i) Q Q := by
  intro x hx
  have zero : dist (word [i] 0) 0 ≤ 1 := by
    rw [dist_zero_right]
    apply coord3 _ _ (by norm_num)
    all_goals cases i <;> norm_num [word,branch,left,right,drift]
  have b := word_dist [i] x 0
  rw [List.length_singleton,pow_one] at b
  apply mem_closedBall.mpr
  change dist (word [i] x) 0 ≤ 3
  linarith only [mem_closedBall.mp hx,b,zero,dist_triangle (word [i] x) (word [i] 0) 0]

theorem word_Q (w : Path) : MapsTo (word w) Q Q := by
  induction w with
  | nil => exact mapsTo_id Q
  | cons i w ih => exact (branch_Q i).comp ih

theorem affine (w : Path) (x : Point) : word w x = partLin w x + word w 0 := by
  rw [partLin_apply,sub_add_cancel]

theorem smooth_word (w : Path) : ContDiff ℝ ∞ (word w) := by
  rw [show word w = fun x => partLin w x + word w 0 from funext (affine w)]
  fun_prop

theorem derivative_word (w : Path) (x : Point) : HasFDerivAt (word w) (partLin w) x := by
  rw [show word w = fun x => partLin w x + word w 0 from funext (affine w)]
  exact (partLin w).hasFDerivAt.add_const _

theorem linear_append (u v : Path) : partLin (u++v) = (partLin u).comp (partLin v) := by
  rw [← (derivative_word (u++v) 0).fderiv,Quad.append]
  exact ((derivative_word u (word v 0)).comp 0 (derivative_word v 0)).fderiv

theorem word_norm (w : Path) : ‖partLin w‖ ≤ (61/100 : ℝ)^w.length := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [partLin_apply,← dist_eq_norm,← dist_zero_right x]
  exact word_dist w x 0

theorem word_unit (w : Path) : ‖partLin w‖ ≤ 1 :=
  (word_norm w).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem lin_onto (w : Path) : Function.Surjective (partLin w) := by
  intro x
  obtain ⟨y,eq⟩ := word_onto w (x+word w 0)
  exact ⟨y,by rw [partLin_apply,eq,add_sub_cancel_right]⟩

def linEquiv (w : Path) : Point ≃L[ℝ] Point :=
  ContinuousLinearEquiv.ofBijective (partLin w)
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr (lin_onto w)))
    (LinearMap.range_eq_top.mpr (lin_onto w))

def undo (w : Path) := (linEquiv w).symm.toContinuousLinearMap

theorem right_inverse (w : Path) (x : Point) : partLin w (undo w x) = x :=
  (linEquiv w).apply_symm_apply x

theorem left_inverse (w : Path) (x : Point) : undo w (partLin w x) = x :=
  (linEquiv w).symm_apply_apply x

theorem undo_append (u v : Path) : undo (u++v) = (undo v).comp (undo u) := by
  ext x : 1
  rw [← left_inverse (u++v) ((undo v).comp (undo u) x),linear_append]
  simp only [ContinuousLinearMap.comp_apply,right_inverse]

def inverseCost : ℝ := 1 + ‖undo [false]‖ + ‖undo [true]‖

theorem cost_large : 1 ≤ inverseCost := by
  unfold inverseCost
  linarith only [norm_nonneg (undo [false]),norm_nonneg (undo [true])]

theorem undo_bound (w : Path) : ‖undo w‖ ≤ inverseCost^w.length := by
  have p : 0 < inverseCost := lt_of_lt_of_le zero_lt_one cost_large
  induction w with
  | nil =>
    have h (x : Point) : undo [] x = x := by
      have := left_inverse [] x
      simpa [partLin_apply,word] using this
    simp only [List.length_nil,pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [h,one_mul])
  | cons i w ih =>
    have h : ‖undo [i]‖ ≤ inverseCost := by
      unfold inverseCost
      cases i <;> linarith [norm_nonneg (undo [false]),norm_nonneg (undo [true])]
    rw [List.length_cons,pow_succ,show i::w = [i]++w from rfl,undo_append]
    exact ((undo w).opNorm_comp_le _).trans (mul_le_mul ih h (norm_nonneg _) (by positivity))

end Critical.Cantor.Jets
end
