import SpectralLeading
import SpectralSpectrum

/-! Per proper exterior degree, these are the literature inputs:
a stationary projective line from the past with nonconcentrated
law, convergence of leading left frames, and the one-step
Poisson equation. The centering constant may be unspecified. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {B : M × A → E →L[ℝ] E} {k d : ℕ} {l : Fin d → ℝ}

local instance : MeasurableSpace (Form E k) := borel _
local instance : BorelSpace (Form E k) := ⟨rfl⟩
local instance : MeasurableSpace (Form E k →L[ℝ] Form E k) := borel _
local instance : BorelSpace (Form E k →L[ℝ] Form E k) := ⟨rfl⟩

structure ExteriorInputs (p : Measure (M × A)) [IsProbabilityMeasure p]
    (B : M × A → E →L[ℝ] E) (k : ℕ) : Prop where
  stationary : ∃ x, Line p (exterior B k) x ∧ Avoids p x
  leading : ∀ᵐ s ∂Critical.Selected.stream p, Leading B k s
  centering : ∃ ψ b K, Bias p (exterior B k) ψ 1 b K

variable [MeasurableSpace (E →L[ℝ] E)] [BorelSpace (E →L[ℝ] E)]

theorem ExteriorInputs.degree (e : ExteriorInputs p B k) (hk : k ≤ d) (rank : finrank ℝ E = d)
    (m : Measurable B) (inj : ∀ i, Function.Injective (B i)) (moment : MatrixMoment p B)
    (rates : Rates p (spectrum B d) l) :
    ∃ z, Degree p (spectrum B d) l k z := by
  haveI : FiniteDimensional ℝ (Form E k) := form_finite k
  have bound := hk.trans rank.ge
  obtain ⟨x,line,avoid⟩ := e.stationary
  obtain ⟨ψ,b,K,c⟩ := e.centering
  have me := exterior_measurable m k
  have detect := line.track me (e.leading.mono fun _ t => t.detected bound inj avoid)
  obtain ⟨z,tick,_,log⟩ := line.cocycle c me (exterior_moment moment bound) detect
  rw [← spectrum_operator rank inj hk] at log
  exact ⟨z,Degree.of_bound rates tick log⟩

variable [StandardBorelSpace A] [Nonempty A] [Countable A] {h : ℝ}

theorem joint_model (pos : 0 < d) (rank : finrank ℝ E = d)
    (m : Measurable B) (inj : ∀ i, Function.Injective (B i)) (moment : MatrixMoment p B)
    (info : MemLp (surprise p) 2 p) (mean : (∫ t, surprise p t ∂p) = h)
    (rates : Rates p (spectrum B d) l) (external : ∀ k, 0 < k → k < d → ExteriorInputs p B k) :
    Nonempty (Joint p (spectrum B d) l (detAbs B) h) :=
  assemble pos rates (det_measurable m) (ae_of_all _ fun t => determinant_positive (inj t))
    (spectrum_determinant rank inj) (det_moment moment (det_measurable m)) info mean
    (fun k pk kd => (external k pk kd).degree kd.le rank m inj moment rates)

end Critical.Selected.Spectral
end
