import Recognition.Volume

/-! # Strict recognition and conditional recovery of the position tail -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Classical BigOperators Topology ENNReal NNReal ProbabilityTheory
namespace Recognition
open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band
universe u

section InformationCap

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
    [MeasurableSMul₂ G (Block d)]
    {g : G → Atlas.Basis (Fin (d+1))}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
    [Nontrivial E] [NeZero d] {e : Module.Basis (Fin d) ℝ E}
variable [Nonempty A] [StandardBorelSpace A]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {mark : A → M} {J κ : A → ℝ} {u : ℝ}
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Thickness
variable {D₀ : G → Square (Fin d)}
open LocalTest.Masked.Infinity LocalTest.Masked.Sensitivity LocalTest

/-- No cap, finiteness, reverse estimates or local trials are assumed. -/
theorem first_information (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hnf : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x)
    (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hl : Letter φ L m)
    (hdense : Infinity.DenseSL (Infinity.essential p (fun a ↦ Infinity.linear (g (L a)).val)))
    (hd : 1 < d) (hm : Coeff m s) (hs : 0 < s) (hb : BlockTest m b)
    (hν : Invariant m ν) (hr : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Ratios ν ((2:ℝ)^τ) 2)
    (ht : Measurable mark) :
    0 ≤ volumeLoss p L g ∧
    excess (iid p) (marks mark) first v ≤ ENNReal.ofReal (volumeLoss p L g) ∧
    (excess (iid p) (marks mark) first v < ENNReal.ofReal (volumeLoss p L g) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ ≤ ε → UniformTest g p hv τ) := by
  obtain ⟨K,hK,hK'⟩ := envelope hl ha hm hs
  obtain ⟨hi,hk,hj⟩ := costs_finite (D₀ := linearPart g) (of_homogeneous ha) hL hK hK'
  have hact : Acts (linearPart g) := of_homogeneous ha
  have hmat : AEMeasurable (fun a => flat (linearPart g (L a))) p :=
    (hact.coords.comp hL).aemeasurable
  have hc := lifted_core (P := g ∘ L) (fun a => ha (L a))
    (basic_coordinates.irred hmat hdense) hnf
  have hspan : Spans ((iid p).map v) point := by
    apply (hc.points point_zero).spans hv
    filter_upwards [he] with w hw
    refine ⟨1,?_⟩
    rw [Function.comp_apply,ha,← hw,one_smul]
  let q := excess (iid p) (marks mark) first v
  have hbound : 0 ≤ volumeLoss p L g ∧ q ≤ ENNReal.ofReal (volumeLoss p L g) :=
    hact.affine_cap hL ht hv he hspan hi hj
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound.2
  refine ⟨hbound.1,hbound.2,fun hgap ↦ ?_⟩
  exact at_support hL hv he ha hnf hφ hz hn hu hl hmat hdense hd hm hs hb hν hr
    ht (u := q.toReal) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin).symm
    (hact.loss_meas.comp hL) (hact.stretch_meas.comp hL.inv) hj hk
    (ae_of_all _ fun a ↦ backward_of_action hact (L a))
    ((ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hgap)

end InformationCap

section TailFormula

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
    [MeasurableSMul₂ G (Block d)]
    {g : G → Atlas.Basis (Fin (d+1))}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]
    {ν : Measure E} [IsProbabilityMeasure ν] {s τ θ : ℝ}
    [Nontrivial E] [NeZero d] {e : Module.Basis (Fin d) ℝ E}
variable [Nonempty A] [StandardBorelSpace A]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] [StandardBorelSpace M]
    {mark : A → M} {J κ : A → ℝ} {u : ℝ}
open scoped Matrix.Norms.Operator
open LocalTest.Masked.Thickness
variable {D₀ : G → Square (Fin d)}
open LocalTest.Masked.Infinity LocalTest.Masked.Sensitivity LocalTest
open LocalTest.Masked.CutRecovery
variable [StandardBorelSpace G] {costs : FirstCut.Rates k}
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
variable {C W V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (W a)]
    [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (C a)]
    [∀ a, StandardBorelSpace (W a)] [∀ a, Nonempty (W a)]
    [∀ a, StandardBorelSpace (V a)]

variable {I : ℕ → Type*} [∀ a, MeasurableSpace (I a)] [∀ a, MeasurableEq (I a)]

/-- The position tail criterion from the joint point and normal law, a
finite drift test, a stationary oscillatory estimate and chart inputs.
The latter inputs are only needed below the determinant capacity. -/
theorem tail_formula (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (ha : ∀ P x, (g P).val *ᵥ Infinity.point x = Infinity.point (P • x))
    (hnf : ∀ x : Block d, ¬∀ᵐ a ∂p, L a • x = x)
    (hφ : Short φ) (hz : MeasurePreserving (φ ∘ z) μ ((iid p).map v))
    (hn : Measurable n) (hu : ∀ x, ‖n x‖ = 1)
    (hl : Letter φ L m)
    (hdense : Infinity.DenseSL (Infinity.essential p (fun a ↦ Infinity.linear (g (L a)).val)))
    (hd : 1 < d) (hm : Coeff m s) (hs : 0 < s) (hb : BlockTest m b)
    (hν : Invariant m ν) (hr : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → Ratios ν ((2:ℝ)^τ) 2)
    (ht : Measurable mark)
    (hg : Lifts g)
    (hcuts : excess (iid p) (marks mark) first v < ENNReal.ofReal (volumeLoss p L g) →
      ∃ (Z : Ξ × (ℕ → A) → CutRecovery.Frame d) (J : Ξ → CutRecovery.Frame d) (H : (ℕ → A) → CutRecovery.Frame d),
        BorelFrame Z ∧ (∀ᵐ x ∂ρ.prod (iid p), Lower (Z x)) ∧
        0 < k ∧ k < d ∧ 0 < costs.margin ∧
        (∀ᵐ z ∂ρ, Across W I (iid p) v (fun w ↦ Z (z,w)) costs) ∧
        SameFlag ρ (iid p) J Z H ∧ Experiments C W V (ρ.prod (iid p)) (observation v) Z ∧
        ∀ᵐ w ∂iid p, Upper ((H w).inv * Infinity.linear (g (L (w 0))).val * (H (tailSeq 1 w)).val)) :
    0 ≤ volumeLoss p L g ∧
    excess (iid p) (marks mark) first v =
      min (rate p L mark) (ENNReal.ofReal (volumeLoss p L g)) ∧
    (rate p L mark ≤ ENNReal.ofReal (volumeLoss p L g) →
      ∀ U : Set (ℕ → A), tail_event p L mark U ↔ seen p (visible mark v) U) := by
  obtain ⟨hc,hq,htest⟩ :=
    first_information hL hv he ha hnf hφ hz hn hu hl hdense hd hm hs hb hν hr ht
  have hact : Acts (linearPart g) := of_homogeneous ha
  let q := excess (iid p) (marks mark) first v
  have hf : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
  have hreal : q.toReal ≤ volumeLoss p L g := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    rwa [ENNReal.toReal_ofReal hc] at h
  have small (h : q.toReal < volumeLoss p L g) : q < ENNReal.ofReal (volumeLoss p L g) :=
    (ENNReal.lt_ofReal_iff_toReal_lt hf).mpr h
  have heq := ENNReal.ofReal_toReal hf
  have hp (h : q.toReal < volumeLoss p L g) : ∃ w : Window, Physical g p L univ hv w := by
    obtain ⟨ε,hε,hu'⟩ := htest (small h)
    obtain ⟨w,_,_,_,hw⟩ := (hu' ε hε le_rfl).physical hε L
    exact ⟨w,hw univ⟩
  have h := FirstCut.affine_from_tests (costs := costs) (C := C) (W := W) (V := V) (ν := ρ)
    hL ht hv he ENNReal.toReal_nonneg hreal heq.symm hg (ae_of_all _ (fun _ ↦ mem_univ _))
    ha hp (hact.coords.comp hL).aemeasurable (fun _ ↦ hdense) (fun _ ↦ hnf)
    (fun e ↦ hcuts (small e))
  rw [heq] at h
  exact ⟨hc,h⟩

end TailFormula

end Recognition
end
