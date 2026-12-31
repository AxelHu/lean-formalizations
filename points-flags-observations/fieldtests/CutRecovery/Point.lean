import CutRecovery.Frames

/-! # From a single recovered cut to the position tail -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Point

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
variable {d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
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

/-- The strict branch starts with a single graph, not a point-readable
basis. The tests of the inverse word on the support are separate inputs. -/
theorem affine_from_cut [NeZero d] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (ha : ∀ P x, (g P).val *ᵥ point x = point (P • x))
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hmat : AEMeasurable (fun a => flat (linear (g (L a)).val)) p)
    (hd : s < cap → DenseSL (essential p (fun a => linear (g (L a)).val)))
    (hn : s < cap → ∀ x : Space d, ¬ ∀ᵐ a ∂p, L a • x = x)
    (hz : s < cap →
      ∃ (Z : Ξ × (ℕ → A) → Frame d) (J : Ξ → Frame d) (H : (ℕ → A) → Frame d) (t : ℕ),
        BorelFrame Z ∧ (∀ᵐ x ∂ν.prod (iid p), Lower (Z x)) ∧
        0 < t ∧ t < d ∧ Visible (ν.prod (iid p)) (observation v) Z t ∧
        SameFlag ν (iid p) J Z H ∧ Experiments C W V (ν.prod (iid p)) (observation v) Z ∧
        ∀ᵐ w ∂iid p, Upper ((H w).inv * linear (g (L (w 0))).val * (H (tailSeq 1 w)).val)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine affine_dense hL hm hv he hs hc hi hg ht ha hr hmat hd hn ?_
  intro h
  obtain ⟨Z,J,H,t,hZ,hlo,hpos,hlt,hvis,hsame,htrial,hstep⟩ := hz h
  obtain ⟨R,hR,hup⟩ := point_frame (X := v) (T := tailSeq 1) (μ := iid p)
    (ν := ν) (D := fun w : ℕ → A ↦ linear (g (L (w 0))).val)
    htrial hv hZ hlo hpos hlt hvis hsame (shift_law p 1) hstep
  exact ⟨R ∘ v,R,fun i j ↦ (hR i j).comp hv,ae_of_all _ fun _ ↦ rfl,hup⟩

end Point

end LocalTest.Masked.CutRecovery
end
