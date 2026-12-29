import SharpOrientation

/-!
## One forward calculation, a matched calculation in the other direction

The top exponent hypothesis is used only for the first orientation.
The second critical family is obtained by transporting the *individual*
leaf drifts. In particular no growth assumption is made on reverse words.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {Ω I D G J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {θ : Ω ≃ᵐ Ω} {H : Past Ω}
  [Group G] {q : I → G} {c : ℝ}
  {w : Ω → ℕ → I} {r : Ω → ℕ → D} {t : Ω → ℕ → ℕ} {M : Ω → ℕ → ℝ}
  [Fintype J] {V : J → Type*} [∀ j, NormedAddCommGroup (V j)]
  [∀ j, NormedSpace ℝ (V j)] [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {A : ∀ j, D → V j →L[ℝ] V j}
  {B C : J → Set (ℝ × Lp ℝ 2 μ)} {a : K → J → ℝ} {L : J → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem sampled_paths {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [bE : BorelSpace E] {d : Ω → E}
    (fw : Forward μ d θ H) (asip : Cuny μ E) (lil : GaussianStrassen E) :
    ∀ᵐ ω ∂μ, Strassen (sums d θ ω) := fw.paths asip lil

theorem Excursion.realize (clock : Excursion μ q w r T A t M c)
    (inj : ∀ j i, Function.Injective (A j i)) (act : PastAction μ θ H)
    (trees : ∀ j, ScalarTree μ θ H r (A j) (B j)) (external : Principles μ) :
    ∃ S : Ω → ℕ → jointSpan B, (∀ j, Family μ S r (A j) (lifted B j)) ∧
      ∀ᵐ ω ∂μ, Strassen (S ω) := by
  let F := jointSpan B
  letI : FiniteDimensional ℝ F := joint_finite trees
  letI : MeasurableSpace F := borel F
  letI bF : BorelSpace F := ⟨rfl⟩
  obtain ⟨d,fw,ev⟩ := Sharp.realize (F := F) act (joint_ticks trees)
  obtain ⟨asip,lil⟩ := external F
  have init : ∀ᵐ x ∂μ, sums d θ x 0 = 0 :=
    Eventually.of_forall fun _ => by simp [sums,partials]
  refine ⟨sums d θ,fun j => ?_,sampled_paths (E := F) (bE := bF) fw asip lil⟩
  exact ((trees j).represented act.ergodic.toMeasurePreserving ev (in_joint B j)).family
    init (inj j) (clock.envelope j)

variable [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {m : I → ℝ}
  [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [Finite G]
  [Fintype K] [Nonempty K]

theorem Tape.oriented (hp : ∀ j, Continuous (T j)) (sq : Second p T m)
    (zero : AtZero p T a L) (hq : Continuous q)
    {B C : J → Set (ℝ × Lp ℝ 2 (spaceLaw p))}
    (trees : ∀ j, Twins (iid p) (readLoop p hq) (grouped p q T j) (B j) (C j))
    (external : Principles (spaceLaw p)) :
    Critical a (lifted B) (fun j => meanTime p q * L j) ∧
    jointValue a C L (meanTime p q) = jointValue a B L (meanTime p q) ∧
    Simultaneous p T a (jointValue a B L (meanTime p q)) ∧
    Simultaneous p (dualFamily T) a (jointValue a B L (meanTime p q)) := by
  have clock := left_clock sq hq
  have reverse := right_clock sq hq
  have inj (j : J) (u : Loop p q) : Function.Injective (grouped p q T j u) :=
    prod_inj (sq.inj j) u.val
  obtain ⟨S,fam,walk⟩ := clock.realize inj (forward (iid p)) (fun j => (trees j).left) external
  obtain ⟨S',fam',walk'⟩ := reverse.realize (fun j u => transpose_inj (inj j u))
    (backward (iid p)) (fun j => (trees j).right) external
  letI := joint_finite (fun j => (trees j).left)
  letI := joint_finite (fun j => (trees j).right)
  have tie := zero.lift (left_law p hq) clock fam walk
  have matched := fun j => (trees j).matchings
  have eq := match_value tie matched (forward (iid p)) (backward (iid p))
  refine ⟨tie,eq,simultaneous (left_law p hq) hq hp sq.inj clock tie fam walk,?_⟩
  rw [← eq]
  have ct : ∀ j, Continuous (dualFamily T j) := fun j => continuous_transpose.comp (hp j)
  exact simultaneous (right_law p hq) (show Continuous q⁻¹ from hq.inv) ct sq.dual.inj
    reverse (tie.matched matched) fam' walk'

end FlagRecovery.Barrier.Passage.Sharp
end
