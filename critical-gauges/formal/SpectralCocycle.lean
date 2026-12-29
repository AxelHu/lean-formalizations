import SpectralLine

/-! The centering input is the BQ one-step identity on deterministic
unit vectors. Independence produces conditional centering. The
bounded correction telescopes along the actual two-sided process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {I X : Type*} [MeasurableSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {p : Measure I} [IsProbabilityMeasure p] {P : I → X →L[ℝ] X}
    {x : (ℤ → I) → X}

variable {ψ : X → ℝ} {b K : ℝ} {z : Lp ℝ 2 (Tape.Law p)}

theorem Line.telescope (o : Line p P x) (bq : Bias p P ψ 1 b K)
    (e : ∀ᵐ w ∂Tape.Law p, z w = score P ψ 1 b (x w) (w 0)) :
    ∀ᵐ w ∂Tape.Law p, ∀ n : ℕ,
      n*b + addUp Tape.shift z w n =
        seen P x w n + ψ (x (Tape.shift^[n] w)) - ψ (x w) := by
  have all : ∀ᵐ w ∂Tape.Law p, ∀ i : ℕ, z (Tape.shift^[i] w) =
      score P ψ 1 b (x (Tape.shift^[i] w)) (w i) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [((Tape.shift_law p).iterate i).quasiMeasurePreserving.ae e] with w eu
    rw [Tape.shift_iter w i 0,zero_add] at eu
    exact eu
  filter_upwards [o.units,o.steps,all] with w unit step eq
  intro n
  induction n with
  | zero =>
    have u : ‖x w‖ = 1 := unit 0
    simp [addUp,seen,walk,block_zero,u]
  | succ n ih =>
    obtain ⟨c,hc,ec⟩ := step n
    have d := eq n
    simp only [score,inv_one,one_mul] at d
    rw [show ψ (P (w n) (x (Tape.shift^[n] w))) = ψ (x (Tape.shift^[n+1] w))
      from (congrArg ψ ec).trans (bq.projective c hc _)] at d
    have s : seen P x w (n+1) = seen P x w n +
        Real.log ‖P (w n) (x (Tape.shift^[n] w))‖ := by
      simpa only [zero_add] using cocycle_succ step unit 0 n
    rw [s,Nat.cast_succ,addUp,Finset.sum_range_succ,← addUp]
    linarith only [ih,d]

variable [FiniteDimensional ℝ X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]

theorem Line.cocycle (o : Line p P x) (bq : Bias p P ψ 1 b K) (mP : Measurable P)
    (moment : MatrixMoment p P) (track : Track p P x) :
    ∃ z : Lp ℝ 2 (Tape.Law p), Tick Tape.past Tape.shift z ∧
      (∀ᵐ w ∂Tape.Law p, z w = score P ψ 1 b (x w) (w 0)) ∧
      Bounded Tape.shift (operatorLog P) b z := by
  obtain ⟨z,tick,c⟩ := bq.tick mP moment (Tape.forward p) (Tape.new_left p) o.past o.unit
  refine ⟨z,tick,c,?_⟩
  filter_upwards [o.telescope bq c,o.control track] with w eq bd
  obtain ⟨C,hc⟩ := bd
  refine ⟨C + 2*K,fun n => ?_⟩
  have d := abs_le.mp (hc n)
  have u := abs_le.mp (bq.bound (x (Tape.shift^[n] w)))
  have v := abs_le.mp (bq.bound (x w))
  exact abs_le.mpr ⟨by linarith only [d,u,v,eq n],by linarith only [d,u,v,eq n]⟩

end Critical.Selected.Spectral
end
