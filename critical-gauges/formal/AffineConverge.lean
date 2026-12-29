import AffineGeometry
import SharpMoments

/-! Arbitrary i.i.d. affine steps. A finite first log moment of the
translation suffices under negative top growth. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
open FlagRecovery.Barrier FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Address
namespace Critical.Selected

variable {I E : Type*} [MeasurableSpace I] {p : Measure I}
    [IsProbabilityMeasure p] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → E →L[ℝ] E) (b : I → E)

omit [NormedSpace ℝ E] in
theorem translation_small (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂stream p, ∀ᶠ n : ℕ in atTop, ‖b (x n)‖ ≤ Real.exp (n*ε) := by
  letI : MeasureSpace I := {volume := p}
  let m := fun i => Real.log (1 + ‖b i‖) / ε
  have nn : 0 ≤ m := fun _ =>
    div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))) he.le
  have base := tsum_prob_mem_Ioi_lt_top (int.div_const ε) nn
  have fin : (∑' n : ℕ, stream p {x | m (x n) ∈ Ioi (n:ℝ)}) < ∞ := by
    convert base using 2
    ext1 n
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => p) n).measure_preimage
      ((int.div_const ε).aemeasurable.nullMeasurable measurableSet_Ioi)
  filter_upwards [ae_eventually_notMem fin.ne] with x hx
  filter_upwards [hx] with n hn
  have le := (div_le_iff₀ he).mp (not_lt.mp (show ¬(n:ℝ) < m (x n) from hn))
  exact (le_add_of_nonneg_left zero_le_one).trans
    ((Real.log_le_iff_le_exp (by positivity : 0 < 1 + ‖b (x n)‖)).mp le)

theorem affine_converges [FiniteDimensional ℝ E]
    (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    {ε : ℝ} (he : 0 < ε)
    (decay : ∀ᵐ x ∂stream p, ∀ᶠ n : ℕ in atTop,
      ‖cylinder D (readWord x n)‖ ≤ Real.exp (n * (-2*ε))) :
    Converges p D b := by
  letI := FiniteDimensional.complete ℝ E
  have series : Summable fun n : ℕ => Real.exp (-ε) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  filter_upwards [decay,translation_small b int he] with x dx bx
  let f := affine (fun i => (D i).toLinearMap) b
  let F n := partialPoint f n x
  have sum : Summable (fun n => dist (F n) (F (n+1))) := by
    refine Summable.of_norm_bounded_eventually series ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [dx,bx] with n hn kn
    rw [Real.norm_of_nonneg dist_nonneg,dist_comm,dist_eq_norm]
    unfold F f
    rw [cylinder_increment]
    apply ((cylinder D _).le_opNorm _).trans
    apply (mul_le_mul hn kn (norm_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by ring))
  apply tendsto_nhds_limUnder
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (fun n => le_rfl) sum)

end Critical.Selected
