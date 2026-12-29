import JetNonflat

/-! A slightly larger ball also sees the inverse images of Q by
either single letter. A normalized reading on a child therefore
controls the oscillation on its parent. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

def radius : ℝ := 6*inverseCost
def hull : Set Point := closedBall 0 radius

theorem radius_large : 3 ≤ radius := by unfold radius; linarith only [cost_large]
theorem radius_pos : 0 < radius := by linarith only [radius_large]
theorem Q_sub : Q ⊆ hull := closedBall_subset_closedBall radius_large
theorem zero_hull : (0:Point) ∈ hull := Q_sub zero_Q
theorem convex_hull : Convex ℝ hull := convex_closedBall _ _

theorem inverse_point (i : Bool) {x : Point} (hx : x ∈ Q) :
    ∃ u ∈ hull, branch i u = x := by
  let y := word [i] 0
  have hy : y ∈ Q := word_Q [i] zero_Q
  have a : ‖x-y‖ ≤ 6 := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle x 0 y,dist_comm (0:Point) y,
      mem_closedBall.mp hx,mem_closedBall.mp hy]
  refine ⟨undo [i] (x-y),?_,?_⟩
  · rw [hull,mem_closedBall,dist_zero_right,radius,mul_comm]
    have h : ‖undo [i]‖ ≤ inverseCost := by simpa using undo_bound [i]
    exact ((undo [i]).le_of_opNorm_le h _).trans
      (mul_le_mul_of_nonneg_left a (zero_le_one.trans cost_large))
  change word [i] (undo [i] (x-y)) = x
  rw [affine,right_inverse]
  exact sub_add_cancel _ _

theorem hull_diam {x y : Point} (hx : x ∈ hull) (hy : y ∈ hull) :
    dist x y ≤ 2*radius := by
  linarith only [dist_triangle x 0 y,dist_comm (0:Point) y,
    mem_closedBall.mp hx,mem_closedBall.mp hy]

theorem hull_cap {g : Point → ℝ} (smooth : ContDiff ℝ ∞ g) (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w : Path, ∀ x ∈ hull, ‖iteratedFDeriv ℝ n g (word w x)‖ ≤ L := by
  have r : 0 ≤ radius+3 := by linarith only [radius_pos]
  obtain ⟨x,_,h⟩ := (isCompact_closedBall (0:Point) (radius+3)).exists_isMaxOn
    ⟨_,mem_closedBall_self r⟩ (smooth.continuous_iteratedFDeriv (nat_lt n).le).norm.continuousOn
  refine ⟨‖iteratedFDeriv ℝ n g x‖,norm_nonneg _,?_⟩
  intro w y hy
  apply h
  have a := (word_dist w y 0).trans (mul_le_of_le_one_left dist_nonneg
    (pow_le_one₀ (by norm_num) (by norm_num)))
  exact mem_closedBall.mpr ((dist_triangle _ (word w 0) _).trans
    (add_le_add (a.trans (mem_closedBall.mp hy)) (mem_closedBall.mp (word_Q w zero_Q))))

theorem hull_lip {g : Point → ℝ} (h : ContDiff ℝ ∞ g) {C : ℝ} {n : ℕ}
    (bd : ∀ x ∈ hull, ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ C)
    {x y : Point} (hx : x ∈ hull) (hy : y ∈ hull) :
    ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g y‖ ≤ C * ‖x-y‖ := by
  apply convex_hull.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.differentiable_iteratedFDeriv (nat_lt n)) z) _ hy hx
  intro z hz
  rw [norm_fderiv_iteratedFDeriv]
  exact bd z hz

end Critical.Cantor.Jets
end
