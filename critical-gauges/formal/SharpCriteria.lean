import SharpMain
import SharpLoops

/-!
## The sharp value and word tests under the original moment hypothesis

All return objects are constructed here from the iid law and the chosen
finite quotient. The remaining inputs are a joint stationary realization
of the one-step diagonal data, the forward martingale ASIP and the Gaussian
functional LIL. No return or original product estimate occurs among them.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I Ω G E J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [bE : BorelSpace E]
  {d : Ω → E} {θ : Ω ≃ᵐ Ω} {H : Past Ω}
  [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
  {w : Ω → ℕ → I} {m : I → ℝ} {q : I → G}

section Joint

variable [Fintype J] [Fintype K] [Nonempty K]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j}
  {B : J → Set (ℝ × E)} {L : J → ℝ} {a : K → J → ℝ}

/-- Simultaneous test on the original support. The explicit value uses the
convex hull of the active joint one-step differences. -/
theorem canonical_joint (hp : ∀ j, Continuous (T j)) (sq : Second p T m)
    (zero : AtZero p T a L) (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (forward : Forward μ d θ H)
    (trees : ∀ j, Tree μ (sums d θ) (readings p hq w) (grouped p q T j) (B j))
    (asip : Cuny μ E) (lil : GaussianStrassen E) :
    Simultaneous p T a (coefficient a B (fun j => meanTime p q * L j) (meanTime p q)) :=
  sharp_joint law hq hp sq.inj zero (sq.clock law hq)
    (fun j u => prod_inj (sq.inj j) u.val) forward trees asip lil

end Joint

section Single

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T : I → V →L[ℝ] V} {B : Set (ℝ × E)}

/-- The one-coordinate version, including the radius of the complexified
operator and the ordinary lower limit of the real operator norm. -/
theorem canonical_one (b : Module.Basis ι ℝ V) (hp : Continuous T)
    (sq : Second (V := fun _ : Unit => V) p (singletonMatrix T) m)
    (zero : ∀ᵐ u ∂iid p, Tendsto (fun n : ℕ => logOp T (readWord u n) / n)
      atTop (𝓝 0))
    (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (forward : Forward μ d θ H)
    (tree : Tree μ (sums d θ) (readings p hq w)
      (fun u : Loop p q => prodOp T u.val) B)
    (asip : Cuny μ E) (lil : GaussianStrassen E) :
    One b p T (coefficient singletonCost (fun _ => B) (fun _ => 0) (meanTime p q)) :=
  sharp_one (A := fun u : Loop p q => prodOp T u.val) b law hq hp (sq.inj ()) zero (sq.clock law hq)
    (fun u : Loop p q => prod_inj (sq.inj ()) u.val) forward tree asip lil

end Single
end FlagRecovery.Barrier.Passage.Sharp
end
