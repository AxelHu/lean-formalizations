import JetHull

/-! Normalize the nonconstant derivatives at zero by one scalar.
A bound on just the next derivative then gives common bounds for
all the lower positive-order derivatives on the convex ball Q. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

def weight (g : Point → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, ‖iteratedFDeriv ℝ (i+1) g 0‖

structure Band (N : ℕ) (C : ℝ) (g : Point → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  unit : weight g N = 1
  high : ∀ x ∈ hull, ‖iteratedFDeriv ℝ (N+1) g x‖ ≤ C

variable {N n : ℕ} {C : ℝ} {g : Point → ℝ}

theorem weight_nonneg (g : Point → ℝ) (N : ℕ) : 0 ≤ weight g N :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem single_le (g : Point → ℝ) (hn : 0 < n) (nN : n ≤ N) :
    ‖iteratedFDeriv ℝ n g 0‖ ≤ weight g N := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ (i+1) g 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (show n < N from nN))

theorem normalize (sm : ContDiff ℝ ∞ g) (p : 0 < weight g N)
    (top : ∀ x ∈ hull, ‖iteratedFDeriv ℝ (N+1) g x‖ ≤ C * weight g N) :
    ∃ c : ℝ, 0 < c ∧ Band N C (c • g) := by
  refine ⟨(weight g N)⁻¹,inv_pos.mpr p,?_,?_,?_⟩
  · exact contDiff_const.smul sm
  · have e : weight ((weight g N)⁻¹ • g) N = (weight g N)⁻¹ * weight g N := by
      unfold weight
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => jet_scale sm _ (inv_pos.mpr p).le _ _
    rw [e,inv_mul_cancel₀ p.ne']
  intro x hx
  rw [jet_scale sm _ (inv_pos.mpr p).le,inv_mul_le_iff₀ p,mul_comm]
  exact top x hx

theorem lower_caps (N : ℕ) (pc : 0 ≤ C) (n : ℕ) (hn : 0 < n) (nN : n ≤ N+1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g, Band N C g → ∀ x ∈ hull, ‖iteratedFDeriv ℝ n g x‖ ≤ L := by
  induction nN using Nat.decreasingInduction with
  | self => exact ⟨C,pc,fun _ h => h.high⟩
  | of_succ n p ih =>
    obtain ⟨L,pl,c⟩ := ih (by omega)
    have pos := radius_pos
    refine ⟨1+L*radius,by positivity,?_⟩
    intro g h x hx
    have a := hull_lip h.smooth (c g h) hx zero_hull
    have b : ‖x-0‖ ≤ radius := (dist_eq_norm _ _).ge.trans (mem_closedBall.mp hx)
    have d := a.trans (mul_le_mul_of_nonneg_left b pl)
    have e := (single_le g hn (show n ≤ N by omega)).trans_eq h.unit
    have z := norm_sub_norm_le (iteratedFDeriv ℝ n g x) (iteratedFDeriv ℝ n g 0)
    linarith only [d,e,z]

theorem lipschitz_band (N : ℕ) (pc : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ g, Band N C g →
      (∀ x ∈ hull, ‖fderiv ℝ g x‖ ≤ L) ∧
      ∀ x ∈ hull, ∀ y ∈ hull, dist (g x) (g y) ≤ L * dist x y := by
  obtain ⟨L,pl,c⟩ := lower_caps N pc 1 (by omega) (by omega)
  refine ⟨L+1,by positivity,?_⟩
  intro g h
  have a (x : Point) (hx : x ∈ hull) : ‖fderiv ℝ g x‖ ≤ L+1 := by
    rw [← norm_iteratedFDeriv_one]
    exact (c g h x hx).trans (by linarith)
  refine ⟨a,?_⟩
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact convex_hull.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z) a hy hx

end Critical.Cantor.Jets
end
