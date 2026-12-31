import Radial.Readings
import FirstCut.Endpoint

/-! # The affine conclusion from the motion and chart estimates -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Radial
open LocalTest.Masked.Directions

section Endpoint

open LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
open LocalTest.Masked.Sensitivity
open Matrix
open LocalTest.Masked.Infinity
variable {d : ℕ} {k : ℕ} {costs : FirstCut.Rates k}
variable {A M : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Space d}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G (Space d)] [MeasurableSMul₂ G (Space d)] {L : A → G}
    [StandardBorelSpace G] [MeasurableMul₂ G]
    {g : G → Basis (Fin (d+1))} {T : Set A}
    {F : (ℕ → A) → Basis (Fin d)}
variable {Ξ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {C W V : ℕ → Type*} [∀ a, MeasurableSpace (C a)] [∀ a, MeasurableSpace (W a)]
    [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (C a)]
    [∀ a, StandardBorelSpace (W a)] [∀ a, Nonempty (W a)]
    [∀ a, StandardBorelSpace (V a)]

variable {I : ℕ → Type*} [∀ a, MeasurableSpace (I a)] [∀ a, MeasurableEq (I a)]

variable {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {μ₃ : Measure Ω₃} [IsProbabilityMeasure μ₃] {J₀ K₀ : A → ℝ}

/-- From the random-walk estimates, the one-word survey and the
propagation experiments. At equality the walk is not needed. -/
theorem affine_from_walk [NeZero d] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hJ : Measurable J₀) (hk : Measurable K₀)
    (hJ' : Integrable J₀ p) (hk' : Integrable K₀ p)
    (hback : ∀ᵐ a ∂p, Backward d (L a) (J₀ a) (K₀ a))
    (hcap : cap = ∫ a, J₀ a ∂p)
    (hr : s < cap → Walk g p L T hv μ₁ μ₂ μ₃)
    (hmat : AEMeasurable (fun a => flat (Infinity.linear (g (L a)).val)) p)
    (hd : s < cap → DenseSL (essential p (fun a => Infinity.linear (g (L a)).val)))
    (hn : s < cap → ∀ x : Space d, ¬ ∀ᵐ a ∂p, L a • x = x)
    (hz : s < cap →
      ∃ (Z : Ξ × (ℕ → A) → CutRecovery.Frame d) (J : Ξ → CutRecovery.Frame d) (H : (ℕ → A) → CutRecovery.Frame d),
        BorelFrame Z ∧ (∀ᵐ x ∂ν.prod (iid p), Lower (Z x)) ∧
        0 < k ∧ k < d ∧ 0 < costs.margin ∧
        (∀ᵐ z ∂ν, Across W I (iid p) v (fun w ↦ Z (z,w)) costs) ∧
        SameFlag ν (iid p) J Z H ∧ Experiments C W V (ν.prod (iid p)) (observation v) Z ∧
        ∀ᵐ w ∂iid p, Upper ((H w).inv * Infinity.linear (g (L (w 0))).val * (H (tailSeq 1 w)).val)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine FirstCut.affine_from_tests (costs := costs) (C := C) (W := W) (V := V) (ν := ν)
    hL hm hv he hs hc hi hg ht ha ?_ hmat hd hn hz
  intro h
  exact physical_of_moments hL hm hv he hs hi hJ hk hJ' hk' hback (h.trans_eq hcap) (hr h)

end Endpoint

end LocalTest.Masked.Radial
end
