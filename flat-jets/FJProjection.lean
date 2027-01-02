import FJDefect

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace FlatJets

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {U : Set E} {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable [FiniteDimensional ℝ E] {f : E → F}

/-- Recover all slots from the last slot and the second derivative. -/
theorem RegularNull.projected_order (h : RegularNull μ U) (hu : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (P : E →L[ℝ] E) (n : ℕ) :
    ∀ᵐ x ∂μ, x ∈ U → residual F P (fderiv ℝ f x) = 0 → ∀ v : Fin n → E,
      iteratedFDeriv ℝ n f x v = iteratedFDeriv ℝ n f x (P ∘ v) := by
  induction n generalizing F with
  | zero =>
    filter_upwards with x
    intro _ _ v
    simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hu (by simp)
    filter_upwards [h.last hu hf P, h.next hu hf P, ih hd] with x hl hn hi
    intro hx hz v
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
      hi hx (hn hx hz) (Fin.init v)]
    exact (residual_zero P _).mp (hl hx hz n (P ∘ Fin.init v)) (v (Fin.last n))

end FlatJets
