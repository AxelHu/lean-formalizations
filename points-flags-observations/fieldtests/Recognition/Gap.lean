import Recognition.Observation

/-! # Single-block tests give a strict-deficit detector -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section Finite

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
    [Nontrivial E] [NeZero d] {e : Module.Basis (Fin d) ℝ E}

structure BlockTest (m : Paired.Action p μ z n) (b : ℕ) : Prop where
  forward : (∫ w, Real.log ‖(word m b).A w‖ ∂Pullback.words p b) < 0
  gap : ∃ u : ℝ, 0 < u ∧ ∀ v : E, ‖v‖ = 1 →
      (∫ w, gain (word m b) v w ∂Pullback.words p b) ≤ -u

theorem finite_test (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hnf : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x)
    (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hl : Letter φ L m) (hf : full e p m.A)
    (hd : 1 < d) (hm : Coeff m s) (hs : 0 < s) (hb : BlockTest m b)
    (hν : Invariant m ν) (hr : Ratios ν ((2:ℝ)^τ) 2)
    (ht : 0 < θ) (hu' : θ ≤ 1/4)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (h : τ * (5*d+10) ≤ θ/2)
    (hdef : ∀ᶠ N : ℕ in atTop, Deficit ((iid p).map v) θ N) :
    UniformTest g p hv τ := by
  have hd' : Module.finrank ℝ E = d := by rw [Module.finrank_eq_card_basis e,Fintype.card_fin]
  have hz' : Measurable z := by
    have hh := φ.symm.continuous.measurable.comp hz.measurable
    simpa only [Function.comp_assoc,Function.comp_def,φ.symm_apply_apply] using hh
  obtain ⟨u,hu₀,h₀⟩ := hb.gap
  have h₁ := word_coeff hm hs b
  obtain ⟨drift,_,_,hc⟩ := Displacement.displacement m hf (hl.no_centre hnf) hz' hn hu
    (by rwa [hd']) h₁ hs hb.forward hu₀ h₀ (hν.all hm hs b)
  obtain ⟨B,hB,hf'⟩ := relative_fields φ ha
  have hp := hc τ B hτ hτ' hB hr
  rw [hd'] at hp
  haveI : IsProbabilityMeasure ((iid p).map v) := Measure.isProbabilityMeasure_map hv.aemeasurable
  exact uniform_test hL hv he hz (hl.realizes b) hf'
    (choices hφ hz h₁ hs ht hu' hτ h hdef hp)

end Finite

section StrictGap

open Matrix
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas LocalTest.Masked.Typical LocalTest.Masked.Descent

variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {G : Type*} [Group G] {L : A → G} {i j k b d : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E ≃L[ℝ] Block d} [MulAction G (Block d)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z n : Ω → E} {m : Paired.Action p μ z n}
    {l : ℕ} {F : Paired.Field E} {Δ X Y B D r a : ℝ} {P R : G}
    {v : (ℕ → A) → Block d}
variable [MeasurableSpace G] [MeasurableInv G] [MeasurableMul₂ G]
    [MeasurableSMul₂ G (Block d)] {R₀ : ℕ} {f : Segment A b l → Fin R₀}
    {U : Set (Fin R₀ × Block d)}
    {g : G → Atlas.Basis (Fin (d+1))}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
    [Nontrivial E] [NeZero d] {e : Module.Basis (Fin d) ℝ E}
variable [Nonempty A] [StandardBorelSpace A]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {mark : A → M} {J κ : A → ℝ} {u : ℝ}

/-- This takes a frequency estimate on the stationary direction
measure. It asks for no prefix estimates or marked Fourier estimates. -/
theorem strict (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hnf : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x)
    (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hl : Letter φ L m) (hf : full e p m.A)
    (hd : 1 < d) (hm : Coeff m s) (hs : 0 < s) (hb : BlockTest m b)
    (hν : Invariant m ν) (hr : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Ratios ν ((2:ℝ)^τ) 2)
    (ht : Measurable mark) (hi : 0 ≤ u)
    (hi' : excess (iid p) (marks mark) first v = ENNReal.ofReal u)
    (hJ : Measurable J) (hk : Measurable κ)
    (hJ' : Integrable J p) (hk' : Integrable κ p)
    (h : ∀ᵐ a ∂p, Backward d (L a) (J a) (κ a))
    (hgap : u < ∫ a, J a ∂p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ ≤ ε → UniformTest g p hv τ := by
  obtain ⟨θ,hθ,hθ',hdef⟩ := deficit_of_moments hL ht hv he hi hi' hJ hk hJ' hk' h hgap
  refine ⟨min 1 (θ/2/(5*d+10)),by positivity,?_⟩
  intro τ hτ he'
  obtain ⟨hτ',h₀⟩ := le_min_iff.mp he'
  exact finite_test hL hv he ha hnf hφ hz hn hu hl hf hd hm hs hb hν (hr τ hτ hτ')
    hθ hθ' hτ hτ' ((le_div_iff₀ (by positivity)).mp h₀) hdef

end StrictGap

end Recognition
end
