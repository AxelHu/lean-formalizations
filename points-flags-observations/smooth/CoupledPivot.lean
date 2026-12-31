import PivotNull
import TransferCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! The two directions can use different extension spaces.
The hypotheses on the reference counts are single and pair
probabilities together with the sum of coupling errors. -/

variable {A Ω ν ι κ : Type} [TopologicalSpace A] [TopologicalSpace Ω]
    [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    [Fintype ν] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {s : Set A} {m : ℕ}
    {X : Type} {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mX} {B E : Set X} {T : X → X}
    {F R : ℕ → Set X} {z : ℕ → ℝ} {G : ℕ → X → ℝ}

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {σ : Measure Y} {τ : Measure Z} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    {π : Y → X} {φ : Z → X} {U : ℕ → Set Y} {V : ℕ → Set Z}

theorem pivot_from_pairs (hs : IsCompact s)
    (C : OpenChart ρ s (Fintype.card κ * (m + 1)) (ν ⊕ Lower ι))
    (hT : Ergodic T μ) (hG : ∀ n, Measurable (G n))
    (hdrop : ∀ᵐ x ∂μ, ∃ c : ℝ, ∀ᶠ n in atTop, G (n+1) x ≤ G n (T x) + c)
    (hF : ∀ n, MeasurableSet (F n)) (hR : ∀ n, MeasurableSet (R n))
    (hrev : ∀ n, (T^[n]) ⁻¹' R n = F n)
    (hpos : ∀ n, 0 ≤ z n) (hzero : Tendsto z atTop (𝓝 0))
    (hf : Counts.Reference σ π μ F U z) (hr : Counts.Reference τ φ μ R V z)
    (hgap : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ F n, (k : ℝ) < G n x)
    (hE : MeasurableSet E) (he : 0 < μ.real E)
    (hB : MeasurableSet[⨆ n, ℱ n] B)
    (hw : ∀ K : ℝ, 1 ≤ K → ∀ᵐ x ∂μ, x ∈ B →
      ∃ L b : ℝ, K ≤ L ∧ 0 < b ∧ ∀ᶠ n in atTop, 0 < G n x → T^[n] x ∈ E →
        RankWindow κ m C K L b (G n x) (1 - posterior μ ℱ B n x)) :
    μ B = 0 := by
  exact pivot_null hs C hT hG hdrop hF hR hrev hpos hzero
    (Counts.transfer hF hf hpos hzero) (Counts.transfer hR hr hpos hzero) hgap hE he hB hw

end FlagRecovery.Smooth
