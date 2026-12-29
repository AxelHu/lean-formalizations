import SpectralIndep
import SpectralCocycle

/-! A measurable comparison on the one-sided path space. There is
no requirement to choose a measurable frame for a limiting flag. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {I X : Type*} [MeasurableSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {p : Measure I} [IsProbabilityMeasure p] {P : I → X →L[ℝ] X}
    {x : (ℤ → I) → X}

def prefixOp (P : I → X →L[ℝ] X) (s : ℕ → I) (n : ℕ) := block (P ∘ s) 0 n

def Detected (P : I → X →L[ℝ] X) (s : ℕ → I) (v : X) :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, ‖prefixOp P s n‖ ≤ k * ‖prefixOp P s n v‖

omit [MeasurableSpace X] [MeasurableSpace I] in
theorem detected_of_lower {s : ℕ → I} {v : X} {c : ℝ}
    (pos : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * ‖prefixOp P s n‖ ≤ ‖prefixOp P s n v‖) :
    Detected P s v := by
  obtain ⟨k,hk⟩ := exists_nat_ge c⁻¹
  refine ⟨k,?_⟩
  filter_upwards [h] with n hn
  rw [mul_comm] at hn
  have b := (le_div_iff₀ pos).mpr hn
  rw [div_eq_inv_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

variable [FiniteDimensional ℝ X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]

omit [MeasurableSpace X] [BorelSpace X] in
theorem prefixOp_measurable (m : Measurable P) (n : ℕ) :
    Measurable (fun s => prefixOp P s n) := by
  induction n with
  | zero =>
    simp only [prefixOp,block_zero]
    exact measurable_const
  | succ n ih =>
    simp only [prefixOp,block_succ,Function.comp_apply,zero_add]
    exact continuous_mul.measurable.comp ((m.comp (measurable_pi_apply _)).prodMk ih)

theorem detected_measurable (m : Measurable P) :
    MeasurableSet {t : (ℕ → I) × X | Detected P t.1 t.2} := by
  simp only [Detected,eventually_atTop,Set.setOf_exists,Set.setOf_forall]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun i =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
  have ml : Measurable (fun t : (ℕ → I) × X => prefixOp P t.1 n) :=
    (prefixOp_measurable m n).comp measurable_fst
  have mv : Measurable (fun t : (ℕ → I) × X => prefixOp P t.1 n t.2) :=
    Sharp.apply_measurable.comp (ml.prodMk measurable_snd)
  exact measurableSet_le ml.norm (measurable_const.mul mv.norm)

theorem Line.track (o : Line p P x) (m : Measurable P)
    (h : ∀ᵐ s ∂Critical.Selected.stream p, ∀ᵐ w ∂Tape.Law p, Detected P s (x w)) :
    Track p P x := by
  have d := past_future o.past (detected_measurable m) h
  filter_upwards [d] with w hw
  obtain ⟨k,b⟩ := hw
  have pos : 0 < (k:ℝ)+1 := by positivity
  refine ⟨_,inv_pos.mpr pos,?_⟩
  filter_upwards [b] with n bn
  rw [inv_mul_le_iff₀ pos]
  exact bn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

end Critical.Selected.Spectral
end
