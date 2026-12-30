import RootDisk

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Series


variable {R : Type*} [NormedField R] {a : ℕ → R} {p s J : ℝ}

variable [CompleteSpace R] (h : Disk p s J) (ha : Cluster a p s)

def normalized (a : ℕ → R) (z : R) (k : ℕ) := z^(k+1) * a k

include h ha

theorem convergence {z : R} (hz : ‖z‖ ≤ J) : Summable (perturbation a z) :=
  Summable.of_norm_bounded ((hasSum_geometric_of_lt_one
    (mul_nonneg (zero_le_one.trans h.base) h.growth) h.gap).mul_left (J*p)).summable
      (small_term h ha hz)

theorem into_disk {z : R} (hz : ‖z‖ ≤ J) : ‖iterateRoot a z‖ ≤ J := by
  have hb := (convergence h ha hz).hasSum.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (mul_nonneg (zero_le_one.trans h.base) h.growth)
      h.gap).mul_left (J*p)) (small_term h ha hz)
  unfold iterateRoot
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact (add_le_add_right hb _).trans h.stable

theorem lip {z y : R} (hz : ‖z‖ ≤ J) (hy : ‖y‖ ≤ J) :
    dist (iterateRoot a z) (iterateRoot a y) ≤ 1/2 * dist z y := by
  rw [dist_eq_norm, iterateRoot, iterateRoot, sub_sub_sub_cancel_left, norm_sub_rev, dist_eq_norm]
  have hb := ((convergence h ha hz).hasSum.sub (convergence h ha hy).hasSum).norm_le_of_bounded
    (((geometric_derivative h).mul_left p).mul_right ‖z-y‖) (diff_term h ha hz hy)
  exact hb.trans (mul_le_mul_of_nonneg_right h.contraction (norm_nonneg _))

theorem exists_z : ∃ z : R, ‖z‖ ≤ J ∧ iterateRoot a z = z := by
  let K : NNReal := ⟨1/2, by norm_num⟩
  let ball := Metric.closedBall (0 : R) J
  have mem (z : R) : z ∈ ball ↔ ‖z‖ ≤ J := by
    unfold ball
    rw [Metric.mem_closedBall, dist_zero_right]
  have stable : Set.MapsTo (iterateRoot a) ball ball :=
    fun z hz => (mem _).mpr (into_disk h ha ((mem z).mp hz))
  have ctr : ContractingWith K (Set.MapsTo.restrict (iterateRoot a) ball ball stable) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · rw [← NNReal.coe_lt_coe, NNReal.coe_one]
      change (1:ℝ)/2 < 1
      norm_num
    intro x y
    exact lip h ha ((mem _).mp x.property) ((mem _).mp y.property)
  have zero : (0 : R) ∈ ball := (mem _).mpr (by rw [norm_zero]; exact zero_le_one.trans h.base)
  obtain ⟨z,hz,eq,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete stable ctr zero (edist_ne_top _ _)
  exact ⟨z,(mem _).mp hz,eq⟩

theorem normalize : ∃ z : R, ‖z‖ ≤ J ∧ Root (normalized a z) (J*p) (J*s) := by
  obtain ⟨z,hz,he⟩ := exists_z h ha
  have hj := zero_le_one.trans h.base
  refine ⟨z,hz,?_,?_,mul_nonneg hj h.size,mul_nonneg hj h.growth,h.gap⟩
  · have sum := (convergence h ha hz).hasSum.add (hasSum_ite_eq (0:ℕ) z)
    have val : (∑' k, perturbation a z k) + z = 1 := by
      unfold iterateRoot at he
      rw [add_comm]
      exact eq_sub_iff_add_eq.mp he.symm
    rw [val] at sum
    apply sum.congr_fun
    intro k
    by_cases hk : k = 0
    · simp [hk, normalized, perturbation, centered]
      ring
    simp [hk, normalized, perturbation, centered]
  intro k hk
  simpa only [normalized, perturbation, centered, if_neg (Nat.ne_of_gt hk), sub_zero]
    using small_term h ha hz k

end Series

end FlagRecovery.Pressure
