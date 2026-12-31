import Likelihood.Frame
import Recognition.Endpoint

/-! # The position tail from first-letter data and chart estimates -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section Destination

open LocalTest.Masked LocalTest.Masked.Directions LocalTest.Masked.FirstCut
open Paired Pullback Alignment Tempo Band Recognition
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
variable [StandardBorelSpace G]
variable {C V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (V a)]
    [∀ a, StandardBorelSpace (C a)] [∀ a, StandardBorelSpace (V a)]
variable {I : ℕ → Type*} [∀ a, MeasurableSpace (I a)] [∀ a, MeasurableEq (I a)]

/-- Below the volume cap only single-path input is needed. The sparse
and dense reports need not have the same depth or alphabet. -/
theorem position_tail (hL : Measurable L) (hv : Measurable v)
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
      ∃ (k : ℕ) (c : FirstCut.Rates k) (N : ℕ → ℕ)
        (F : (ℕ → A) → CutRecovery.Frame d) (R : CutRecovery.Frame d),
        BorelFrame F ∧ (∀ᵐ w ∂iid p, Lower (F w)) ∧
        0 < k ∧ k < d ∧ 0 < c.margin ∧ 0 ≤ c.s ∧
        excess (iid p) (marks mark) first v = ENNReal.ofReal c.s ∧
        Tendsto N atTop atTop ∧ Graphs I N p v F c ∧ Strips C V p v F c.s ∧
        ∀ᵐ w ∂iid p, Upper ((R * F w).inv * Infinity.linear (g (L (w 0))).val *
          (R * F (tailSeq 1 w)).val)) :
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
  have hu : Measurable (fun z : A × Block d ↦ L z.1 • z.2) :=
    (hL.comp measurable_fst).smul measurable_snd
  have h := affine_dense hL ht hv he ENNReal.toReal_nonneg hreal heq.symm hg
    (ae_of_all _ (fun _ ↦ mem_univ _)) ha hp (hact.coords.comp hL).aemeasurable
    (fun _ ↦ hdense) (fun _ ↦ hnf) (by
      intro e
      obtain ⟨k,c,N,F,R,hF,hlo,h₀,hk,hm',hs',hi',hN,hG,hS,hup⟩ := hcuts (small e)
      obtain ⟨Q,hQ,heQ⟩ := Likelihood.point_frame hv hF hlo hu he ht hi' hs'
        h₀ hk hm' hN hG hS
      refine ⟨fun w ↦ R * F w,fun y ↦ R * Q y,left_frame R hF,?_,hup⟩
      filter_upwards [heQ] with w hw
      exact congrArg (R * ·) hw)
  rw [heq] at h
  exact ⟨hc,h⟩

end Destination

end Likelihood
end
