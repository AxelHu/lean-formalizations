import SharpASIP
import SharpTree
import SharpOne
import SharpExponent

/-!
## Assembly from one-step stationary data

The clock and the original letters live on the same auxiliary space as
the flags. The Gaussian coupling is independent of this choice. Both
conclusions are stated under the original iid law.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I D Ω G E J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {d : Ω → E} {θ : Ω ≃ᵐ Ω} {H : Past Ω}
  [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
  {w : Ω → ℕ → I} {r : Ω → ℕ → D} {t : Ω → ℕ → ℕ} {M : Ω → ℕ → ℝ}
  {c : ℝ} {q : I → G}

section Joint

variable [Fintype J] [Fintype K] [Nonempty K]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {A : ∀ j, D → V j →L[ℝ] V j}
  {B : J → Set (ℝ × E)} {L : J → ℝ} {a : K → J → ℝ}

/-- Simultaneous sharp test. There are no asymptotic pathwise assumptions
on the products other than the given top growth rates. -/
theorem sharp_joint (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (hp : ∀ j, Continuous (T j)) (inj : ∀ j i, Function.Injective (T j i))
    (zero : AtZero p T a L) (e : Excursion μ q w r T A t M c)
    (ri : ∀ j i, Function.Injective (A j i))
    (forward : Forward μ d θ H) (tree : ∀ j, Tree μ (sums d θ) r (A j) (B j))
    (asip : Cuny μ E) (lil : GaussianStrassen E) :
    Simultaneous p T a (coefficient a B (fun j => c*L j) c) := by
  have walk := forward.paths asip lil
  have init : ∀ᵐ x ∂μ, sums d θ x 0 = 0 :=
    Eventually.of_forall fun _ => by simp [sums,partials]
  have fam := fun j => (tree j).family init (ri j) (e.envelope j)
  exact simultaneous law hq hp inj e (zero.lift law e fam walk) fam walk

end Joint

section Single

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T : I → V →L[ℝ] V} {A : D → V →L[ℝ] V} {B : Set (ℝ × E)}

/-- The scalar specialization has exactly one exponent hypothesis. -/
theorem sharp_one (b : Module.Basis ι ℝ V)
    (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (hp : Continuous T) (inj : ∀ i, Function.Injective (T i))
    (zero : ∀ᵐ u ∂iid p, Tendsto (fun n : ℕ => logOp T (readWord u n) / n)
      atTop (𝓝 0))
    (e : Excursion (V := fun _ : Unit => V) μ q w r
      (singletonMatrix T) (singletonMatrix A) t M c)
    (ri : ∀ i, Function.Injective (A i))
    (forward : Forward μ d θ H) (tree : Tree μ (sums d θ) r A B)
    (asip : Cuny μ E) (lil : GaussianStrassen E) :
    One b p T (coefficient singletonCost (fun _ => B) (fun _ => 0) c) := by
  have tie : AtZero (W := fun _ : Unit => V) p (singletonMatrix T) singletonCost
      (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one, fun _ => zero, ⟨(),by simp [weight]⟩, fun _ => by simp [weight]⟩
  have joint := sharp_joint law hq (fun _ => hp) (fun _ => inj) tie e
    (fun _ => ri) forward (fun _ => tree) asip lil
  simp only [mul_zero] at joint
  exact one b inj joint

end Single
end FlagRecovery.Barrier.Passage.Sharp
end
