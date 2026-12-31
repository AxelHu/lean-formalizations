import Radial.Laws

/-! # The same prefix event for all proposed transformations -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Choice

open LocalTest.Masked.FirstCut

variable {J : Type*} [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    {σ : Measure J} [IsProbabilityMeasure σ] {d : ℕ} [NeZero d]
    {p : Plan} {v : J → Block d} {β θ : ℝ} {η : Measure (Block d)} [IsProbabilityMeasure η]

def Patches (v : J → Block d) (σ : Measure J) (M β : ℝ) : Prop :=
  ∃ U : Fin d → Set J, (∀ i, ENNReal.ofReal β ≤ σ (U i)) ∧
    ∀ e : Fin d → J, (∀ i, e i ∈ U i) → Dual (v ∘ e) M

/-- One Borel set works for all proposed laws at this scale.
The laws may be represented by different auxiliary randomizations. -/
theorem choose_test (hp : p.Valid) (ht : 0 < θ) (hu : θ ≤ 1/4)
    (hdef : Deficit η θ p.N) (hb : 0 ≤ β) (hB : Patches v σ p.M β) :
    ∃ E : Set (J × Block d), MeasurableSet E ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {ρ : Measure (J × Block d)}, Near p μ σ η ρ →
          β*θ/d - p.δ ≤ ρ.real E) ∧
      (∀ {Λ Ω : Type*} [MeasurableSpace Λ] [MeasurableSpace Ω]
        (ν : Measure Λ) [IsProbabilityMeasure ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
        {ρ : Measure (J × Block d)}, Away p ν μ v ρ →
          ρ.real E ≤ p.δ + (p.δ + p.charge d (Fintype.card J) θ)) := by
  obtain ⟨B,hσ,hd⟩ := hB
  obtain ⟨g,hg,_,hl⟩ := hdef.lists ht hu hp.refine hp.tube hp.dual hb B hσ hd hp.mesh
  refine ⟨p.rule g,accepted_m,?_,?_⟩
  · intro Ω _ μ _ ρ h
    have hx : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hf := (div_le_iff₀' hx).mpr hl
    exact sub_le_iff_le_add'.mpr (hf.trans (h.accept g))
  intro Λ Ω _ _ ν _ μ _ ρ h
  exact Away.accept hp hg h

end Choice

section Physical

open LocalTest.Masked.FirstCut
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A G Y : Type*} [MeasurableSpace A] [MeasurableSpace G] [MeasurableSpace Y]
    [Group G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G} {T : Set A}
    {z : (ℕ → A) → Y} {hz : Measurable z} {k i j : ℕ}
    {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I} {w : Window}
    {S : Set G} {x : G}
    {d : ℕ} [NeZero d] {η : Measure (Block d)} [IsProbabilityMeasure η]
    {J : Type*} [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
    {σ : Measure J} [IsProbabilityMeasure σ] {v : J → Block d}
    {Ξ Λ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Λ] [MeasurableSpace Ω]
    {ξ : Measure Ξ} [IsProbabilityMeasure ξ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Plan} {β θ : ℝ} {f : (Fin k → A) × Y → J × Block d}

/-- The decision set is pulled back to the observed prefix and
the proposed image. No distributional parameter is visible to it. -/
theorem at_scale (hp : P.Valid) (ht : 0 < θ) (hu : θ ≤ 1/4)
    (hdef : Deficit η θ P.N) (hb : 0 ≤ β) (hB : Patches v σ P.M β)
    (hmin : w.b ≤ β*θ/d - P.δ)
    (hmax : P.δ + (P.δ + P.charge d (Fintype.card J) θ) ≤ w.H * (2:ℝ)^(-(w.γ*i)))
    (hf : Measurable f)
    (hn : ∀ y ∈ S, rel (g x) (g y) ≤ w.B / (2:ℝ)^(j+i) →
      Near P ξ σ η ((row p G hz k y).map f))
    (ha : ∀ y ∈ S, (2:ℝ)^(-(w.τ*i)) / (w.B*2^j) ≤ rel (g x) (g y) →
      rel (g x) (g y) ≤ w.B / (2:ℝ)^j → Away P ν μ v ((row p G hz k y).map f)) :
    AtScale g p hz w S x i j k := by
  obtain ⟨E,hm,h₁,h₂⟩ := choose_test hp ht hu hdef hb hB
  refine ⟨f ⁻¹' E,hf hm,?_,?_⟩
  · intro y hy he
    rw [Measure.real,← Measure.map_apply hf hm]
    exact hmin.trans (h₁ ξ (hn y hy he))
  intro y hy h₃ h₄
  rw [Measure.real,← Measure.map_apply hf hm]
  exact (h₂ ν μ (ha y hy h₃ h₄)).trans hmax

end Physical

end LocalTest.Masked.Radial
end
