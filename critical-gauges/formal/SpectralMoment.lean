import SpectralProduct

/-! One common second logarithmic moment controls the full
determinant and every proper exterior cocycle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : I → E →L[ℝ] E} {k d : ℕ}

theorem volume_height {B : E →L[ℝ] E} (inj : Function.Injective B)
    (hk : k ≤ finrank ℝ E) : height (pull k B) ≤ (k:ℝ) * height B := by
  have up := pull_norm_bound k (norm_nonneg B) (fun x => B.le_opNorm x)
  have h := Real.log_le_log (positive_volume inj hk) up
  rw [Real.log_pow] at h
  exact h

theorem volume_moment {B : E →L[ℝ] E} {c : ℝ} (h : Sharp.TwoSided B c)
    (hk : k ≤ finrank ℝ E) : Sharp.TwoSided (pull k B) (k*c) := by
  have step {D : E →L[ℝ] E} (i : Function.Injective D) : Function.Injective (pull k D) :=
    pull_injective _ ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp i)
  obtain ⟨F,fi,e,up⟩ := h.back
  refine ⟨step h.inj,(volume_height h.inj hk).trans (mul_le_mul_of_nonneg_left h.up
    (Nat.cast_nonneg _)),pull k F,step fi,?_,(volume_height fi hk).trans
      (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _))⟩
  rw [← pull_mul,right_cancel h.inj e,pull_one]

theorem det_control {B : E →L[ℝ] E} {c : ℝ} (h : Sharp.TwoSided B c)
    (rank : finrank ℝ E = d) : |Real.log (|B.det|)| ≤ d*c := by
  have v := volume_moment h rank.ge
  haveI : Nontrivial (Form E d) := form_nontrivial rank.ge
  obtain ⟨F,fi,e,up⟩ := v.back
  have t := comp_log fi v.inj
  rw [e,height,norm_one,Real.log_one] at t
  rw [← determinant_volume rank]
  exact abs_le.mpr ⟨by unfold height at t up; linarith only [t,up],v.up⟩

variable [MeasurableSpace I] {p : Measure I}

def detAbs (T : I → E →L[ℝ] E) (i : I) := |(T i).det|

theorem exterior_moment (h : MatrixMoment p T) (hk : k ≤ finrank ℝ E) :
    MatrixMoment p (exterior T k) := by
  obtain ⟨b,m,e⟩ := h
  exact ⟨_,m.const_mul (k:ℝ),e.mono fun _ u => volume_moment u hk⟩

theorem det_moment (h : MatrixMoment p T) (m : Measurable (detAbs T)) :
    MemLp (fun i => Real.log (detAbs T i)) 2 p := by
  obtain ⟨b,mom,e⟩ := h
  apply (mom.const_mul (finrank ℝ E : ℝ)).mono' m.log.aestronglyMeasurable
  filter_upwards [e] with i h
  rw [Real.norm_eq_abs]
  exact det_control h rfl

variable [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

omit [FiniteDimensional ℝ E] in
theorem det_measurable (m : Measurable T) : Measurable (detAbs T) :=
  (ContinuousLinearMap.continuous_det.measurable.comp m).abs

omit [FiniteDimensional ℝ E] in
theorem exterior_measurable (m : Measurable T) (k : ℕ)
    [MeasurableSpace (Form E k →L[ℝ] Form E k)] [BorelSpace (Form E k →L[ℝ] Form E k)] :
    Measurable (exterior T k) := by
  have c : Continuous (pull (E := E) k) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
  exact c.measurable.comp m

end Critical.Selected.Spectral
end
