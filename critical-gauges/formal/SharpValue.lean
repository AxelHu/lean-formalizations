import SharpScalar
import SharpCriteria

/-!
## Sharp value from unnormalized real one-step cocycles

The canonical constant now lives in a concrete subspace of L² of the
joint stationary law. No nonsingularity, independence of coordinates,
or Gaussian approximation of the original processes is assumed.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {Ω I G J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : Ω ≃ᵐ Ω} {past : Past Ω}
    [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    {p : Measure I} [IsProbabilityMeasure p]
    [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    {w : Ω → ℕ → I} {m : I → ℝ} {q : I → G}

/-- The two probabilistic literature inputs, only for *finite* spans of
real L² functions and in the forward direction. -/
def Principles (μ : Measure Ω) :=
  ∀ (F : Submodule ℝ (Lp ℝ 2 μ)) [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F], Cuny μ F ∧ GaussianStrassen F

section Joint

variable [Fintype J] [Fintype K] [Nonempty K]
    {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
    {T : ∀ j, I → V j →L[ℝ] V j}
    {B : J → Set (ℝ × Lp ℝ 2 μ)} {L : J → ℝ} {a : K → J → ℝ}

def jointValue (a : K → J → ℝ) (B : J → Set (ℝ × Lp ℝ 2 μ)) (L : J → ℝ) (c : ℝ) :=
  coefficient a (fun j => liftTo (jointSpan B) (B j)) (fun j => c*L j) c

theorem joint (hp : ∀ j, Continuous (T j)) (sq : Second p T m)
    (zero : AtZero p T a L) (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (act : PastAction μ θ past)
    (trees : ∀ j, ScalarTree μ θ past (readings p hq w) (grouped p q T j) (B j))
    (external : Principles μ) :
    Simultaneous p T a (jointValue a B L (meanTime p q)) := by
  let F := jointSpan B
  letI : FiniteDimensional ℝ F := joint_finite trees
  letI : MeasurableSpace F := borel F
  letI bF : BorelSpace F := ⟨rfl⟩
  obtain ⟨d,fw,ev⟩ := realize (F := F) act (joint_ticks trees)
  obtain ⟨asip,lil⟩ := external F
  exact canonical_joint (E := F) (bE := bF) hp sq zero law hq fw
    (fun j => (trees j).represented act.ergodic.toMeasurePreserving ev (in_joint B j)) asip lil

end Joint

section Single

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {T : I → V →L[ℝ] V} {B : Set (ℝ × Lp ℝ 2 μ)}

theorem single (b : Module.Basis ι ℝ V) (hp : Continuous T)
    (sq : Second (V := fun _ : Unit => V) p (singletonMatrix T) m)
    (zero : ∀ᵐ u ∂iid p, Tendsto (fun n : ℕ => logOp T (readWord u n) / n)
      atTop (𝓝 0))
    (law : MeasurePreserving w μ (iid p)) (hq : Continuous q)
    (act : PastAction μ θ past)
    (tree : ScalarTree μ θ past (readings p hq w)
      (fun u : Loop p q => prodOp T u.val) B)
    (external : Principles μ) :
    One b p T (jointValue singletonCost (fun _ => B) (fun _ => 0) (meanTime p q)) := by
  have tie : AtZero (W := fun _ : Unit => V) p (singletonMatrix T) singletonCost
      (fun _ => 0) :=
    ⟨fun _ _ => zero_le_one, fun _ => zero, ⟨(),by simp [weight]⟩, fun _ => by simp [weight]⟩
  exact one b (sq.inj ()) (joint (fun _ => hp) sq tie law hq act (fun _ => tree) external)

end Single
end FlagRecovery.Barrier.Passage.Sharp
end
