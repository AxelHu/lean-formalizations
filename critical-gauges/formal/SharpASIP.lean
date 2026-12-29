import SharpJoint
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
## The two probabilistic inputs and transfer across couplings

Cuny, *Bernoulli* 21 (2015), Corollary 2.6, is used only in forward
time. The Strassen input concerns independent standard Gaussian vectors.
The coupling has the right marginal law; it need not project onto the
original space. Compact inner regularity of the path law permits descent
even without postulating that the Strassen predicate is Borel.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

/-- Descent for an arbitrary predicate under a continuous projection. -/
theorem descend {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : X → Y} (law : MeasurePreserving f μ ν) (cont : Continuous f)
    {P : Y → Prop} (h : ∀ᵐ x ∂μ, P (f x)) : ∀ᵐ y ∂ν, P y := by
  rw [ae_iff] at h ⊢
  by_contra bad
  let N := toMeasurable μ {x | ¬P (f x)}
  have zero : μ N = 0 := by unfold N; rw [measure_toMeasurable,h]
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  obtain ⟨K,sub,compact,small⟩ :=
    mN.compl.exists_isCompact_diff_lt (measure_ne_top μ Nᶜ) bad
  have incl : {y | ¬P y} ⊆ (f '' K)ᶜ := by
    rintro _ hy ⟨x,hx,rfl⟩
    exact sub hx (subset_toMeasurable μ _ hy)
  apply small.not_ge
  refine (measure_mono incl).trans ?_
  rw [← law.measure_preimage (compact.image cont).measurableSet.compl.nullMeasurableSet]
  have b : f ⁻¹' (f '' K)ᶜ ⊆ N ∪ (Nᶜ \ K) := by
    intro x hx
    by_cases hn : x ∈ N
    · exact Or.inl hn
    · exact Or.inr ⟨hn,fun k => hx ⟨x,k,rfl⟩⟩
  exact (measure_mono b).trans ((measure_union_le _ _).trans (by rw [zero,zero_add]))

variable {Ω E : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

def partials (d : ℕ → E) (n : ℕ) := ∑ i ∈ range n, d i

/-- Unit covariance is the choice of orthonormal coordinates in the
span of the one-step differences. This includes the zero-dimensional law. -/
structure Standard (γ : Measure E) : Prop where
  gaussian : IsGaussian γ
  centered : (∫ x, x ∂γ) = 0
  covariance : ∀ u v : E, (∫ x, ⟪x,u⟫_ℝ * ⟪x,v⟫_ℝ ∂γ) = ⟪u,v⟫_ℝ

/-- The standard Gaussian functional LIL. This is an explicit literature
input, in the finite-partition energy formulation on the interpolation grid. -/
def GaussianStrassen (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] : Prop :=
  ∀ (γ : Measure E) [IsProbabilityMeasure γ], Standard γ →
    ∀ᵐ u ∂iid γ, Strassen (partials u)

structure Past (Ω : Type*) where
  sets : MeasurableSpace Ω

/-- The *forward* filtration is H, θ⁻¹H, θ⁻²H, ... . -/
structure Forward (μ : Measure Ω) (d : Ω → E) (θ : Ω ≃ᵐ Ω)
    (H : Past Ω) : Prop where
  ergodic : Ergodic θ μ
  le : H.sets ≤ m
  increasing : H.sets ≤ H.sets.comap θ
  adapted : Measurable[H.sets.comap θ] d
  square : Integrable (fun x => ‖d x‖^2) μ
  centered : ∀ s, MeasurableSet[H.sets] s → (∫ x in s, d x ∂μ) = 0
  covariance : ∀ u v : E, (∫ x, ⟪d x,u⟫_ℝ * ⟪d x,v⟫_ℝ ∂μ) = ⟪u,v⟫_ℝ

def increments (d : Ω → E) (θ : Ω ≃ᵐ Ω) (x : Ω) (n : ℕ) :=
  d (θ^[n] x)

def sums (d : Ω → E) (θ : Ω ≃ᵐ Ω) (x : Ω) := partials (increments d θ x)

/-- Cuny's forward ASIP, expressed as a coupling of the two path laws. -/
def Cuny (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] : Prop :=
  ∀ (d : Ω → E) (θ : Ω ≃ᵐ Ω) (H : Past Ω), Forward μ d θ H →
    ∃ (ν : Measure ((ℕ → E) × (ℕ → E))) (_ : IsProbabilityMeasure ν)
      (γ : Measure E) (_ : IsProbabilityMeasure γ), Standard γ ∧
      MeasurePreserving Prod.fst ν (μ.map (increments d θ)) ∧
      MeasurePreserving Prod.snd ν (iid γ) ∧
      ∀ᵐ u ∂ν, Tendsto
        (fun n => ‖partials u.1 n - partials u.2 n‖ / iteratedScale n) atTop (𝓝 0)

variable {d : Ω → E} {θ : Ω ≃ᵐ Ω} {H : Past Ω}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Forward.measurable (h : Forward μ d θ H) : Measurable d :=
  h.adapted.mono ((MeasurableSpace.comap_mono h.le).trans
    θ.measurable.comap_le) le_rfl

theorem Forward.paths (h : Forward μ d θ H) (asip : Cuny μ E)
    (lil : GaussianStrassen E) :
    ∀ᵐ x ∂μ, Strassen (sums d θ x) := by
  obtain ⟨ν,hν,γ,hγ,std,left,right,err⟩ := asip d θ H h
  have gauss := right.quasiMeasurePreserving.ae (lil γ std)
  have both : ∀ᵐ u ∂ν, Strassen (partials u.1) := by
    filter_upwards [gauss,err] with u str lim
    exact str.transfer lim
  have original : ∀ᵐ u ∂μ.map (increments d θ), Strassen (partials u) :=
    descend left continuous_fst both
  have inc : Measurable (increments d θ) :=
    measurable_pi_lambda _ fun n => h.measurable.comp (θ.measurable.iterate n)
  exact ae_of_ae_map inc.aemeasurable original

end FlagRecovery.Barrier.Passage.Sharp
end
