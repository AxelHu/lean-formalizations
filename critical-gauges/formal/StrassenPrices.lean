import MarkedGauge
import SharpKernel

/-! Passing from the path theorem used for word criteria to all the
scalar peak statements used in the marked covering argument. -/
noncomputable section
open Filter Topology InnerProductSpace MeasureTheory Measure Set
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem strassen_prices {S : ℕ → V} (walk : Strassen S) (z : V) :
    Ties.Peak (fun n => ⟪S n,z⟫_ℝ / iteratedScale n) ‖z‖ := by
  intro ε he
  by_cases hz : z = 0
  · subst z
    simp [he, neg_lt_zero.mpr he]
    infer_instance
  have p := norm_pos_iff.mpr hz
  have ident (n : ℕ) : ⟪S n,z⟫_ℝ / iteratedScale n = ⟪scaled S n n,z⟫_ℝ := by
    rw [scaled, real_inner_smul_left, div_eq_inv_mul]
  simp_rw [ident]
  constructor
  · filter_upwards [walk.bound (ε / 2 / ‖z‖) (by positivity)] with n hn
    apply lt_of_le_of_lt (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn p.le)
    rw [add_mul,one_mul,div_mul_cancel₀ _ p.ne']
    linarith
  · have un : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']
    obtain ⟨r,hr,lim⟩ := walk.line un.le
    have t := (lim.endpoint hr).inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))
    rw [one_smul,real_inner_smul_left,real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ p.ne',one_mul] at t
    by_contra bad
    obtain ⟨k,hk,lk⟩ := ((hr.eventually (not_frequently.mp bad)).and
      (t.eventually_const_lt (sub_lt_self _ he))).exists
    exact hk lk

end Critical.Selected
