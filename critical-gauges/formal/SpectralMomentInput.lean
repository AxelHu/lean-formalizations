import SpectralJoint

/-! The original logarithmic moment, with the natural logarithm
convention of the formalization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {I : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : I → E →L[ℝ] E} {k d : ℕ}

def logSize (B : E →L[ℝ] E) := Real.log (max ‖B‖ ‖B.inverse‖)

theorem regular {B : E →L[ℝ] E} (inj : Function.Injective B) : B.IsInvertible := by
  have sur := LinearMap.surjective_of_injective (f := B.toLinearMap) inj
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur),rfl⟩

theorem two_sided [Nontrivial E] {B : E →L[ℝ] E} (inj : Function.Injective B) :
    Sharp.TwoSided B (logSize B) := by
  have i := regular inj
  refine ⟨inj,Real.log_le_log (norm_pos_iff.mpr (inj_nonzero inj)) (le_max_left _ _),
    B.inverse,i.inverse.injective,i.inverse_comp_self,?_⟩
  exact Real.log_le_log (norm_pos_iff.mpr (inj_nonzero i.inverse.injective)) (le_max_right _ _)

variable [MeasurableSpace I] {p : Measure I}

theorem matrix_moment [Nontrivial E] (inj : ∀ i, Function.Injective (T i))
    (sq : MemLp (fun i => logSize (T i)) 2 p) :
    MatrixMoment p T := ⟨_,sq,ae_of_all _ fun i => two_sided (inj i)⟩

theorem logSize_nonneg [Nontrivial E] {B : E →L[ℝ] E} (inj : Function.Injective B) :
    0 ≤ logSize B := by
  have h := two_sided inj
  obtain ⟨F,fi,e,up⟩ := h.back
  have t := comp_log fi inj
  rw [e,height,norm_one,Real.log_one] at t
  linarith only [t,up,h.up]

end Critical.Selected.Spectral
end
