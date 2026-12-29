import ActualWalk
import FlagCarrier
import SpectralFlag
import SpectralMomentInput

/-! Conditional singularity of the limiting partial flag. The limiting
law, metric and exterior-line inputs are expressed prior to selecting
singular bases. The log-singular-value model is built on the iid tape. -/
noncomputable section
open MeasureTheory Measure Set
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open Critical.Returns
namespace Critical.Selected.Spectral

variable {d : ℕ} {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {B : M × A → Endo d} {h : ℝ} {l : Fin d → ℝ}
    [MeasurableSpace (Endo d)] [BorelSpace (Endo d)]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {q : Fin d}

variable [MeasurableMul₂ (Endo d)] {m : ℕ} {K : Cuts d}
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem singular_flags
    (hd : 0 < d) (mb : Measurable B) (inj : ∀ i, Function.Injective (B i))
    (dense : DensePositive p hd B inj) (logMoment : MemLp (fun i => logSize (B i)) 2 p)
    (sq : MemLp (surprise p) 2 p) (mean : (∫ t, surprise p t ∂p) = h)
    (gap : StrictAnti l) (rates : Rates p (spectrum B d) l)
    (lines : ∀ k, 0 < k → k < d → ExteriorInputs p B k)
    (clt : ReductiveInput d) (external : Principles (Tape.Law p))
    (e : Fin m ≃ K.roots)
    (X : (ℕ → M × A) → Cuts.Mat d)
    (obs : (K.levels → Submodule ℝ (Fin d → ℝ)) → E)
    (limits : FlagInputs p B K X obs)
    (hp : 0 < h) (room : h ≤ ∑ i, (rootCost K.roots l ∘ e) i) :
    ∃ (q : Fin m) (θ c : ℝ), θ ∈ Ioc (0:ℝ) 1 ∧ criticalPrice q θ (rootCost K.roots l ∘ e) = h ∧
      0 < c ∧ ∀ᵐ x ∂Critical.Selected.stream p.fst, ∃ Y : Set E, MeasurableSet Y ∧
        ((infinitePi (fun i => p.condKernel (x i))).map (fun y => obs (K.flag (X (pack (x,y)))))) Yᶜ = 0 ∧
        Measure.mkMetric (binaryGauge (level q θ) c) Y = 0 := by
  haveI : Nontrivial (Critical.Returns.Space d) :=
    (Module.finrank_pos_iff (R := ℝ)).mp ((rankD d).symm ▸ hd)
  have moment := matrix_moment inj logMoment
  obtain ⟨Z⟩ := joint_model hd (rankD d) mb inj moment sq mean rates lines
  let R := actualWalk hd mb inj dense moment
  obtain ⟨S,hx,ho,eq⟩ := limits.setup mb inj
  change flagReadings S = spectrum B d at eq
  rw [← eq] at Z R rates
  have c := flag_carrier S e Z R clt external sq gap hp room rates
  unfold FlagSetup.output at c
  rw [hx,ho] at c
  exact c

end Critical.Selected.Spectral
