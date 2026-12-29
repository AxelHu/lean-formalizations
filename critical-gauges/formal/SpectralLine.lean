import SpectralAssemble

/-! The stationary line is the past-measurable, one-step input.
All products below put the latest action on the left. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {I X : Type*} [MeasurableSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {p : Measure I} [IsProbabilityMeasure p] {P : I → X →L[ℝ] X}
    {x : (ℤ → I) → X}

structure Line (p : Measure I) [IsProbabilityMeasure p] (P : I → X →L[ℝ] X)
    (x : (ℤ → I) → X) : Prop where
  past : Measurable[Tape.past.sets] x
  unit : ∀ᵐ w ∂Tape.Law p, ‖x w‖ = 1
  step : ∀ᵐ w ∂Tape.Law p, ∃ c : ℝ, c ≠ 0 ∧ P (w 0) (x w) = c • x (Tape.shift w)

def walk (P : I → X →L[ℝ] X) (w : ℤ → I) (n : ℕ) : X →L[ℝ] X :=
  block (fun i : ℕ => P (w i)) 0 n

def operatorLog (P : I → X →L[ℝ] X) (w : ℤ → I) (n : ℕ) := Real.log ‖walk P w n‖

def seen (P : I → X →L[ℝ] X) (x : (ℤ → I) → X) (w : ℤ → I) (n : ℕ) :=
  Real.log ‖walk P w n (x w)‖

def Track (p : Measure I) [IsProbabilityMeasure p] (P : I → X →L[ℝ] X)
    (x : (ℤ → I) → X) :=
  ∀ᵐ w ∂Tape.Law p, ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c * ‖walk P w n‖ ≤ ‖walk P w n (x w)‖

theorem Line.units (o : Line p P x) :
    ∀ᵐ w ∂Tape.Law p, ∀ n : ℕ, ‖x (Tape.shift^[n] w)‖ = 1 :=
  ae_all_iff.mpr fun n => ((Tape.shift_law p).iterate n).quasiMeasurePreserving.ae o.unit

theorem Line.steps (o : Line p P x) :
    ∀ᵐ w ∂Tape.Law p, ∀ n : ℕ, ∃ c : ℝ, c ≠ 0 ∧
      P (w n) (x (Tape.shift^[n] w)) = c • x (Tape.shift^[n+1] w) := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [((Tape.shift_law p).iterate n).quasiMeasurePreserving.ae o.step] with w e
  rw [Function.iterate_succ_apply']
  rw [Tape.shift_iter w n 0,zero_add] at e
  exact e

theorem Line.control (o : Line p P x) (track : Track p P x) :
    ∀ᵐ w ∂Tape.Law p, ∃ K : ℝ, ∀ n : ℕ, |operatorLog P w n - seen P x w n| ≤ K := by
  filter_upwards [o.units,o.steps,track] with w unit step bound
  obtain ⟨c,hc,lim⟩ := bound
  apply extend_bound (C := -Real.log c)
  filter_upwards [lim] with n low
  have u : ‖x w‖ = 1 := unit 0
  have high := (walk P w n).le_opNorm (x w)
  rw [u,mul_one] at high
  have pv : 0 < ‖walk P w n (x w)‖ := block_nonzero step unit 0 n
  have po := pv.trans_le high
  have h := Real.log_le_log (mul_pos hc po) low
  rw [Real.log_mul hc.ne' po.ne'] at h
  rw [operatorLog,seen,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log pv high))]
  linarith only [h]

end Critical.Selected.Spectral
end
