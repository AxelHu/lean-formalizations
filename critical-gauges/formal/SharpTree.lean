import SharpFactor

/-!
## Induction on an actual flag

The leaf hypotheses are one-step identities and stationary marginal
estimates. They contain no uniform estimates over windows of the path.
In particular a joint martingale is used even for dependent coordinates.
-/

noncomputable section
open MeasureTheory Filter Topology
namespace FlagRecovery.Barrier.Passage.Sharp

universe u

variable {Ω D E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {w : Ω → ℕ → D}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Ω → ℕ → E}

/-- At a leaf, P is the proximal representation of a diagonal block T.
The positive multiplier r and the bounded correction ψ are not normalized
away. Return letters can be taken in the support of the return law. -/
inductive Tree (μ : Measure Ω) (S : Ω → ℕ → E) (w : Ω → ℕ → D) :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
      [FiniteDimensional ℝ V], (D → V →L[ℝ] V) → Set (ℝ × E) → Prop where
  | factor {V X : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
      [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
      {T : D → V →L[ℝ] V} {P : D → X →L[ℝ] X} {a r C K M : ℝ} {z : E}
      {H : ℕ → MeasurableSpace Ω} {x : ℕ → Ω → X} {f : ℕ → Ω → X →L[ℝ] ℝ}
      {ψ : Ω → ℕ → ℝ}
      (h : Stationary μ H w P x f)
      (avoid : ∀ v : X, v ≠ 0 → ∀ᵐ g ∂μ.map (f 0), g v ≠ 0)
      (reg : ∀ᵐ g ∂μ.map (f 0),
        (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map (x 0)) ≤ ENNReal.ofReal M)
      (pr : 0 < r) (compare : ∀ u, |logOp P u - r * logOp T u| ≤ C)
      (one : ∀ᵐ ω ∂μ, Centered (P ∘ w ω) (fun i => x i ω) (ψ ω) r a (S ω) z)
      (bounded : ∀ᵐ ω ∂μ, ∀ i, |ψ ω i| ≤ K) :
      Tree μ S w T {(a,z)}
  | split {V X Y : Type u}
      [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y] [FiniteDimensional ℝ Y]
      {T : D → V →L[ℝ] V} {R : D → X →L[ℝ] X} {Q : D → Y →L[ℝ] Y}
      {P U : Set (ℝ × E)}
      (e : Extension T R Q) (l : Tree μ S w R P) (q : Tree μ S w Q U) :
      Tree μ S w T (P ∪ U)

variable {V X : Type u}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {T : D → V →L[ℝ] V} {R : D → X →L[ℝ] X} {P : Set (ℝ × E)}

theorem envelope_mono (h : ∀ᵐ x ∂μ, Envelope (T ∘ w x))
    (inj : ∀ i, Function.Injective (T i)) (ri : ∀ i, Function.Injective (R i))
    {C : ℝ} (c : 1 ≤ C) (le : ∀ u, ‖prodOp R u‖ ≤ C * ‖prodOp T u‖) :
    ∀ᵐ x ∂μ, Envelope (R ∘ w x) := by
  have b (i : D) : height (R i) ≤ Real.log C + height (T i) := by
    have cmp : ‖R i‖ ≤ C * ‖T i‖ := by simpa [prodOp] using le [i]
    have log := Real.log_le_log (norm_pos_iff.mpr (inj_nonzero (ri i))) cmp
    rwa [Real.log_mul (zero_lt_one.trans_le c).ne'
      (norm_pos_iff.mpr (inj_nonzero (inj i))).ne'] at log
  have small := (tendsto_const_nhds (x := Real.log C)).div_atTop scale_top
  filter_upwards [h] with x hx
  intro ε he
  filter_upwards [hx _ (half_pos he), small.eventually_lt_const (half_pos he),
    scale_pos] with n hn hsmall pn
  intro i hi
  refine (b (w x i)).trans ?_
  have est : height (T (w x i)) ≤ ε / 2 * iteratedScale n := hn i hi
  linarith only [est,(div_lt_iff₀ pn).mp hsmall]

variable [FiniteDimensional ℝ V] [IsProbabilityMeasure μ]

theorem Tree.family (h : Tree μ S w T P)
    (init : ∀ᵐ ω ∂μ, S ω 0 = 0) (inj : ∀ i, Function.Injective (T i))
    (env : ∀ᵐ x ∂μ, Envelope (T ∘ w x)) : Family μ S w T P := by
  induction h with
  | factor a avoid reg pr compare one bounded =>
    exact a.family avoid reg inj pr compare one init bounded
  | split e _ _ l q =>
    obtain ⟨_,hc,cmp⟩ := e.compare_norms
    have ri := e.inj_left inj
    have qi := e.inj_right inj
    exact Family.join e inj env
      (l ri (envelope_mono env inj ri hc fun u => (cmp u).1))
      (q qi (envelope_mono env inj qi hc fun u => (cmp u).2))

end FlagRecovery.Barrier.Passage.Sharp
end
