import SpectralForms
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! A constant limit of Cesàro means of a stationary difference must
vanish. Uniform integrability passes to averages, so no ergodic theorem
or independent limit theorem for the cocycle is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

variable {z : Lp ℝ 2 ν}

omit [IsProbabilityMeasure ν] in
theorem mean_zero (tick : Tick past shift z) : (∫ w, z w ∂ν) = 0 := by
  obtain ⟨f,_,eq,h⟩ := tick
  simpa only [Measure.restrict_univ,integral_congr_ae eq] using h Set.univ MeasurableSet.univ

def series (shift : W ≃ᵐ W) (z : Lp ℝ 2 ν) (i : ℕ) : W → ℝ := z ∘ shift^[i]

theorem shift_ui (keep : MeasurePreserving shift ν ν) (z : Lp ℝ 2 ν) :
    UniformIntegrable (series shift z) 1 ν := by
  have sz := (Lp.stronglyMeasurable z)
  apply uniformIntegrable_of le_rfl (by norm_num)
    (fun i => (sz.comp_measurable (keep.iterate i).measurable).aestronglyMeasurable)
  intro ε ep
  obtain ⟨M,mp,t⟩ := ((Lp.memLp z).mono_exponent (by norm_num : (1:ENNReal) ≤ 2)).eLpNorm_indicator_norm_ge_pos_le sz ep
  refine ⟨⟨M,mp.le⟩,fun i => ?_⟩
  let A := {w : W | M ≤ ‖z w‖}
  have e : {w | (⟨M,mp.le⟩ : NNReal) ≤ ‖series shift z i w‖₊}.indicator
      (series shift z i) = (A.indicator (fun w => z w)) ∘ shift^[i] := by
    funext w
    rw [Function.comp_apply,← Set.indicator_comp_right]
    rfl
  have m : MeasurableSet A := measurableSet_le measurable_const sz.measurable.norm
  exact le_trans (congrArg (fun f : W → ℝ => eLpNorm f 1 ν) e).le
    ((eLpNorm_comp_measurePreserving (sz.indicator m).aestronglyMeasurable (keep.iterate i)).le.trans t)

def averages (shift : W ≃ᵐ W) (z : Lp ℝ 2 ν) (n : ℕ) (w : W) :=
  addUp shift z w n / n

theorem average_ui (keep : MeasurePreserving shift ν ν) (z : Lp ℝ 2 ν) :
    UniformIntegrable (averages shift z) 1 ν := by
  have e : averages shift z = fun n =>
      (∑ i ∈ Finset.range n, series shift z i) / (n : W → ℝ) := by
    ext n w
    simp [averages,addUp,Finset.sum_apply,series]
  rw [e]
  exact uniformIntegrable_average_real le_rfl (shift_ui keep z)

theorem average_mean (keep : MeasurePreserving shift ν ν) (tick : Tick past shift z)
    (n : ℕ) : (∫ w, averages shift z n w ∂ν) = 0 := by
  have u := shift_ui keep z
  have i (j : ℕ) : Integrable (series shift z j) ν := memLp_one_iff_integrable.mp (u.memLp j)
  have e (j : ℕ) : (∫ w, z (shift^[j] w) ∂ν) = 0 := by
    rw [← integral_map (keep.iterate j).measurable.aemeasurable
      (Lp.stronglyMeasurable z).aestronglyMeasurable,(keep.iterate j).map_eq,mean_zero tick]
  unfold averages addUp
  rw [integral_div,integral_finset_sum _ (f := fun j w => z (shift^[j] w)) (fun j _ => i j)]
  simp [e]

theorem average_limit (act : PastAction ν shift past) (tick : Tick past shift z)
    {b : ℝ} (lim : ∀ᵐ w ∂ν, Tendsto (fun n => averages shift z n w) atTop (𝓝 b)) :
    b = 0 := by
  have u := average_ui act.ergodic.toMeasurePreserving z
  have t := tendsto_Lp_finite_of_tendsto_ae le_rfl (by norm_num) u.aestronglyMeasurable
    (memLp_const b) u.unifIntegrable lim
  have r := tendsto_integral_of_L1' _ (integrable_const b)
    (Eventually.of_forall fun n => memLp_one_iff_integrable.mp (u.memLp n)) t
  simp only [average_mean act.ergodic.toMeasurePreserving tick,integral_const,
    probReal_univ,one_smul] at r
  exact tendsto_nhds_unique r tendsto_const_nhds

end Critical.Selected.Spectral
end
