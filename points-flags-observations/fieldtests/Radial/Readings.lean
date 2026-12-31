import Radial.Choice
import Radial.Growth

/-! # The physical criterion from one-step data and the motion estimates -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Finish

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

variable {τ γ M B C₁ C₂ : ℝ}

/-- What the motion and the spectral estimates have to supply at
a given scale. All lists and decisions are produced afterwards. -/
def Reading (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p]
    (hz : Measurable z) (η : Measure (Block d))
    (ξ : Measure Ξ) (ν : Measure Λ) (μ : Measure Ω)
    (τ γ M β B : ℝ) (S : Set G) (x : G) (i j k : ℕ) : Prop :=
  ∃ (m : ℕ) (r : ℝ) (v : Fin m → Block d) (σ : Measure (Fin m))
    (f : (Fin k → A) × Y → Fin m × Block d),
    0 < r ∧ IsProbabilityMeasure σ ∧ Patches v σ M β ∧ Measurable f ∧
    (∀ y ∈ S, rel (g x) (g y) ≤ B / (2:ℝ)^(j+i) →
      Near (setting τ γ i m M r) ξ σ η ((row p G hz k y).map f)) ∧
    (∀ y ∈ S, tiny τ i / (B*2^j) ≤ rel (g x) (g y) →
      rel (g x) (g y) ≤ B / (2:ℝ)^j →
      Away (setting τ γ i m M r) ν μ v ((row p G hz k y).map f))

def Readings (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p]
    (L : A → G) (T : Set A)
    (hz : Measurable z) (η : Measure (Block d))
    (ξ : Measure Ξ) (ν : Measure Λ) (μ : Measure Ω)
    (τ γ M β B C₁ C₂ : ℝ) : Prop :=
  ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, C₁*i ≤ j → ∀ n : ℕ, 0 < n →
    ∀ x ∈ position L '' words T n, ∃ k : ℕ, k ≤ ⌈C₂*i⌉₊ ∧
      Reading g p hz η ξ ν μ τ γ M β B (position L '' words T n) x i j k

theorem physical_of_readings (ht : 0 < θ) (hu : θ ≤ 1/4)
    (hdef : ∀ᶠ N : ℕ in atTop, Deficit η θ N)
    (hm : 0 ≤ M) (hb : 0 < β) (hB : 0 < B)
    (hτ : 0 < τ) (hg : 0 < γ) (hγ : γ ≤ τ) (h : τ * (5*d+10) ≤ θ/2)
    (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (hr : Readings g p L T hz η ξ ν μ τ γ M β B C₁ C₂) :
    ∃ w : Window, Physical g p L T hz w := by
  let b := min 1 (β * θ / d / 2)
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hb' : 0 < b := by unfold b; positivity
  have hm' : ∀ᶠ i : ℕ in atTop, b ≤ β * θ / d - tiny γ i := by
    filter_upwards [(tiny_tendsto hg).eventually (ge_mem_nhds hb')] with i hi
    linarith only [hi,show b ≤ β * θ / d / 2 from min_le_right _ _]
  unfold Readings at hr
  obtain ⟨i₀,h₀⟩ := eventually_atTop.1 (hr.and ((large_grid.eventually hdef).and
    (hm'.and (setting_bounds ht hu hm hτ hγ h))))
  let w : Window := ⟨b,γ,τ,B,6,C₁,C₂,i₀,hb',min_le_left _ _,hg,hτ,hB,by norm_num,h₁,h₂⟩
  refine ⟨w,?_⟩
  intro i hi j hj n hn x hx
  obtain ⟨hh,hs,hmn,hbds⟩ := h₀ i hi
  obtain ⟨k,hk,m,r,v,σ,f,hp,hσ,hp',hf,hn',ha⟩ := hh j hj n hn x hx
  obtain ⟨hv,hx'⟩ := hbds m r hp
  refine ⟨k,hk,?_⟩
  haveI := hσ
  apply at_scale hv ht hu hs hb.le hp' hmn _ hf hn' ha
  rw [Fintype.card_fin]
  exact hx'

end Finish

section From

open LocalTest.Masked.FirstCut
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A M : Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A]
    [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M}
    {d : ℕ} {v : (ℕ → A) → Block d}
    {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MulAction G (Block d)] [MeasurableSMul₂ G (Block d)] {L : A → G}
    {s : ℝ} {J k : A → ℝ}

variable [NeZero d]
variable {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I} {T : Set A}
    {Ξ Λ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Λ] [MeasurableSpace Ω]
    {ξ : Measure Ξ} [IsProbabilityMeasure ξ] {ν : Measure Λ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- No information, list or decision assumption is imposed in
the input on the random walk. -/
def Walk (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p] (L : A → G)
    (T : Set A) (hv : Measurable v) (ξ : Measure Ξ) (ν : Measure Λ) (μ : Measure Ω) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1/4 →
    ∃ τ γ R β B C₁ C₂ : ℝ, 0 ≤ R ∧ 0 < β ∧ 0 < B ∧
      0 < τ ∧ 0 < γ ∧ γ ≤ τ ∧ τ * (5*d+10) ≤ θ/2 ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      Readings g p L T hv ((iid p).map v) ξ ν μ τ γ R β B C₁ C₂

theorem physical_of_moments (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hJ : Measurable J) (hk : Measurable k)
    (hJ' : Integrable J p) (hk' : Integrable k p)
    (h : ∀ᵐ a ∂p, Backward d (L a) (J a) (k a))
    (hgap : s < ∫ a, J a ∂p)
    (hr : Walk g p L T hv ξ ν μ) : ∃ w : Window, Physical g p L T hv w := by
  haveI : IsProbabilityMeasure ((iid p).map v) := Measure.isProbabilityMeasure_map hv.aemeasurable
  obtain ⟨θ,ht,hu,hdef⟩ := deficit_of_moments hL hm hv he hs hi hJ hk hJ' hk' h hgap
  obtain ⟨τ,γ,R,β,B,C₁,C₂,hR,hb,hB,hp,hg,hγ,ht',h₁,h₂,hr'⟩ := hr θ ht hu
  exact physical_of_readings ht hu hdef hR hb hB hp hg hγ ht' h₁ h₂ hr'

end From

end LocalTest.Masked.Radial
end
