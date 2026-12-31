import Infinity.Frames
import Sensitivity.Recovery

/-! # From a readable direction frame to exact product recovery -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Infinity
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

section Carry

variable {d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
variable {A : Type*} [MeasurableSpace A]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Space d}
variable {G : Type*} [Group G] [MulAction G (Space d)] {L : A → G}
    {g : G → Basis (Fin (d+1))} {F : (ℕ → A) → Basis (Fin d)}
theorem carries (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hc : AffineCore p (g ∘ L) 0)
    (hir : ∀ k, Irred p (fun a => compound k (linear (g (L a)).val)))
    (hv : Measurable v) (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hf : BorelFrame F)
    (hu : ∀ᵐ w ∂iid p,
      Upper (((F w)⁻¹ : Basis _).val * linear (g (L (w 0))).val * (F (tailSeq 1 w)).val)) :
    Carries p g L (fun w => frame (v w) (F w)) := by
  refine ⟨frame_meas hv hf,?_,full_frame hc hir v F⟩
  filter_upwards [hu,he] with w hw hw'
  rw [hw',Units.val_mul,Units.val_mul]
  exact lift_triangle (ha _) _ hw

end Carry

section Bridge

variable {d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
variable {A M : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Space d}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G (Space d)] [MeasurableSMul₂ G (Space d)] {L : A → G}
    [StandardBorelSpace G] [MeasurableMul₂ G]
    {g : G → Basis (Fin (d+1))} {T : Set A}
    {F : (ℕ → A) → Basis (Fin d)}
/-- Exact product information from affine tests and a readable linear
flag. Irreducibility is imposed only on the linear representation
and its exterior powers. -/
theorem affine {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hl : s < cap → Irred p (fun a => linear (g (L a)).val))
    (hir : s < cap → ∀ k, Irred p (fun a => compound k (linear (g (L a)).val)))
    (hn : s < cap → ∀ x : Space d, ¬ ∀ᵐ a ∂p, L a • x = x)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis (Fin d)) (R : Space d → Basis (Fin d)),
      BorelFrame F ∧ (∀ᵐ w ∂iid p, F w = R (v w)) ∧
      ∀ᵐ w ∂iid p,
        Upper (((F w)⁻¹ : Basis _).val * linear (g (L (w 0))).val * (F (tailSeq 1 w)).val)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  have hcore (h : s < cap) : AffineCore p (g ∘ L) 0 :=
    lifted_core (fun a => ha (L a)) (hl h) (hn h)
  refine single_point hL hm hv he hs hc hi hg ht hr ?_ ?_
  · intro h
    exact ⟨point,0,0,point_zero,origin d,distance_point,ha,(hcore h).points point_zero⟩
  intro h
  obtain ⟨F,R,hf,hR,hu⟩ := hz h
  refine ⟨_,fun x => frame x (R x),carries ha (hcore h) (hir h) hv he hf hu,?_⟩
  filter_upwards [hR] with w hw
  rw [hw]

end Bridge

end LocalTest.Masked.Infinity
end
