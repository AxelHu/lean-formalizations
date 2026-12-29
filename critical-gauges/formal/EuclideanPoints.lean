import ActualWalk
import SpectralMomentInput
import PointCarrier

/-! Conditional singularity for the Euclidean affine series under the
hypotheses in Section 19, relative to the cited probabilistic and
random-matrix results. All first-return, model and carrier inputs are
constructed here. -/
noncomputable section
open MeasureTheory Measure Set Filter Topology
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

variable [MeasurableSpace (Space d)] [BorelSpace (Space d)] [MeasurableMul₂ (Endo d)]

theorem singular_points
    (hd : 0 < d) (mb : Measurable B) (inj : ∀ i, Function.Injective (B i))
    (dense : DensePositive p hd B inj) (logMoment : MemLp (fun i => logSize (B i)) 2 p)
    (sq : MemLp (surprise p) 2 p) (mean : (∫ t, surprise p t ∂p) = h)
    (gap : StrictAnti l) (rates : Rates p (spectrum B d) l)
    (lines : ∀ k, 0 < k → k < d → ExteriorInputs p B k)
    (clt : ReductiveInput d) (external : Principles (Tape.Law p))
    (two : 2 ≤ d) (neg : l ⟨0,hd⟩ < 0)
    (b : M × A → Space d) (mf : Measurable (fun y : (M × A) × Space d => B y.1 y.2 + b y.1))
    (int : Integrable (fun i => Real.log (1 + ‖b i‖)) p)
    (hp : 0 < h) (room : h ≤ -∑ i, l i)
    (imbalance : h = -∑ i, l i → ¬∀ᵐ t ∂p, mass p t = |(B t).det|) :
    ∃ X : (ℕ → M × A) → Space d, Measurable X ∧
      (∀ᵐ t ∂Critical.Selected.stream p, Tendsto (fun n => walkPoint B b n t) atTop (𝓝 (X t))) ∧
    ∃ (q : Fin d) (θ c : ℝ), θ ∈ Ioc (0:ℝ) 1 ∧ criticalPrice q θ (-l) = h ∧
      0 < c ∧ ∀ᵐ x ∂Critical.Selected.stream p.fst, ∃ Y : Set (Space d), MeasurableSet Y ∧
        ((infinitePi (fun i => p.condKernel (x i))).map (fun a => X (pack (x,a)))) Yᶜ = 0 ∧
        Measure.mkMetric (binaryGauge (level q θ) c) Y = 0 := by
  haveI : Nontrivial (Critical.Returns.Space d) :=
    (Module.finrank_pos_iff (R := ℝ)).mp ((rankD d).symm ▸ hd)
  have moment := matrix_moment inj logMoment
  obtain ⟨Z⟩ := joint_model hd (rankD d) mb inj moment sq mean rates lines
  let R := actualWalk hd mb inj dense moment
  have matchSign : spectra (d := d) B = spectrum B d := by
    funext n y i
    rw [spectra,Pi.neg_apply,point_sign,neg_neg]
  rw [← matchSign] at Z R rates
  have ne : ∃ i j, l i ≠ l j :=
    ⟨⟨1,two⟩,⟨0,hd⟩,(gap (show (⟨0,hd⟩ : Fin d) < ⟨1,two⟩ from Nat.zero_lt_one)).ne⟩
  exact point_carrier B b (rankD d) inj mb mf int Z R clt external sq
    (fun i => (gap.antitone (show (⟨0,hd⟩ : Fin d) ≤ i from Nat.zero_le _)).trans_lt neg)
    ne hp room imbalance rates

end Critical.Selected.Spectral
