import Descent.Frames
import Descent.Tests

/-! # The law of the steps, the information identity and the original tail -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent

section Resolve

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {g : G → Basis I} {T : Set A}
/-- Run the strict-gap proof on the actual increments. The tracking
construction may wait until their law is known to be purely atomic. -/
theorem resolve {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : ∀ (q : Measure G) [IsProbabilityMeasure q], MeasurePreserving L p q →
      ∀ y : (ℕ → G) → Y, Measurable y → (∀ᵐ w ∂iid p, v w = y (steps L w)) →
      s < cap → (∃ S : Set G, S.Countable ∧ ∀ᵐ z ∂q, z ∈ S) →
      Tracked (iid q) y (fun n => (g ∘ position id) ∘ takeWord n)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  let q := p.map L
  haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map hL.aemeasurable
  have hq : MeasurePreserving L p q := ⟨hL,rfl⟩
  let r : G → M := fun _ => Classical.arbitrary M
  have hr' : Measurable r := measurable_const
  obtain ⟨y,hy,h',he'⟩ := read_steps hq hv he
  have ht' := image_full hq ht
  have hi' := (excess_eq hq hm hr' hv hy h').symm.trans hi
  have ha (h : s < cap) := rings_step hq h' (hr h) hy
  have hd' (h : s < cap) : Transfer g ((iid q).map y) := by
    rw [← law_step hq hy h']
    exact hd h
  have hh : ENNReal.ofReal s = min (rate q id r) (ENNReal.ofReal cap) ∧
      (rate q id r ≤ ENNReal.ofReal cap →
        ∀ E : Set (ℕ → G), tail_event q id r E ↔ seen q (visible r y) E) := by
    refine chart_recovery (I := I) measurable_id hr' (delayed r hy he') he' hs hc hi'
      (coords g id) ?_ ?_
    · intro h
      obtain ⟨u',hu⟩ := ha h
      obtain ⟨k,hk⟩ := hu.local_gap hg (Set.injOn_id _) ht' measurable_id
      exact hk.mono fun x hx => ⟨k,hx⟩
    intro h hcnt E hf hn _
    have htr := hz q hq y hy h' h hcnt
    obtain ⟨u',hu⟩ := ha h
    obtain ⟨S,hS,hS'⟩ := hcnt
    obtain ⟨x,hx⟩ := hn
    have ht'' := hu.restrict (show S ∩ L '' T ⊆ L '' T from inter_subset_right)
    exact ⟨x,hx,u',charts ht'' hg (hS.mono inter_subset_left) (hS'.and ht')
      measurable_id he' (hd' h) hs hi' htr hr' hf hx⟩
  rw [rate_eq hq hm hr']
  exact ⟨hh.1,fun h => lift_events hq hm hr' (fun _ => Subsingleton.elim _ _)
    (delayed m hv he) h' (hh.2 h)⟩

end Resolve

section Atomic

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {g : G → Basis I} {T : Set A}
omit [MeasurableInv G] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
/-- The actual step law is countably supported. Neither an entropy
hypothesis on the step law nor any tracking assumption enters this argument. -/
theorem atomic
    (hL : Measurable L) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : Probe.info (iid p) first v ≠ ∞)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : Rings g p L T hv u) :
    ∃ S : Set G, S.Countable ∧ ∀ᵐ a ∂p, L a ∈ S := by
  let q := p.map L
  haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map hL.aemeasurable
  have hq : MeasurePreserving L p q := ⟨hL,rfl⟩
  obtain ⟨y,hy,h',he'⟩ := read_steps hq hv he
  have hi' : excess (iid q) (marks (fun _ : G => ())) first y ≠ ∞ := by
    rw [Probe.trivial_base (measurable_marks measurable_const) measurable_first hy,
      ← info_eq hq hy h']
    exact hi
  have hs := step_of_finite measurable_id measurable_const hy he' hi'
  obtain ⟨u',hu⟩ := rings_step hq h' hr hy
  obtain ⟨k,hk⟩ := hu.local_gap hg (Set.injOn_id _) (image_full hq ht) measurable_id
  obtain ⟨S,hS,hs'⟩ := windows measurable_id hy he' hs (coords g id)
    (hk.mono fun x hx => ⟨k,hx⟩)
  exact ⟨S,hS,hq.quasiMeasurePreserving.ae hs'⟩

end Atomic

section Raw

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {T : Set A}
section
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] {g : G → Basis I}
/-- The local theorem on the original alphabet. The annular tests
can inspect the full raw word, including independent auxiliary randomness. -/
theorem raw_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : s < cap → Tracked (iid p) v (fun n => (g ∘ position L) ∘ takeWord n)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine resolve hL hm hv he hs hc hi hg ht hr hd ?_
  intro q _ hq y hy he' h _
  exact tracking_step hq hv hy he' (hz h)

end

variable {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {g : G → Basis I}
/-- Countability is used for the action and never for its labels. -/
theorem frame_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hl : s < cap → LightSteps p g L)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine resolve hL hm hv he hs hc hi hg ht hr hd ?_
  intro q _ hq y hy he' h hcnt
  obtain ⟨S,hS,hS'⟩ := hcnt
  obtain ⟨F,R,hf',hr'⟩ := hz h
  have hx : ∀ᵐ w ∂iid p, F w = (R ∘ y) (steps L w) := by
    filter_upwards [he',hr'] with w hw hw'
    rw [hw',hw]
    rfl
  obtain ⟨d,hd',heD⟩ := adapted_step hq hx (hf'.adapted hg)
  exact hd'.tracking hS hS' (R := R) heD (budget_step hq ((hl h).budget hg))

end Raw

section Cases

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {g : G → Basis I} {T : Set A}
/-- Full flag model on a compact observation space. The same
planes witness tight alignment and deterministic prediction. -/
theorem raw_flag [CompactSpace Y] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hl : s < cap → LightSteps p g L)
    (hp : s < cap → ∃ R : Y → Basis I, BorelFrame R ∧
      (∀ i, Plane p L g R (initial i)) ∧
      ∀ x y : Y, (∀ r i j,
        normal (R x) (initial r) i * normal (R x) (initial r) j =
        normal (R y) (initial r) i * normal (R y) (initial r) j) → x = y) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine frame_recovery hL hm hv he hs hc hi hg ht hr ?_ hl ?_
  · intro h
    obtain ⟨R,_,hf,hsep⟩ := hp h
    exact flags (k := level) initial hf hsep hv he
  intro h
  obtain ⟨R,hR,hf,_⟩ := hp h
  exact ⟨R ∘ v,R,carries_of_planes hR hf hv he,ae_of_all _ fun _ => rfl⟩

open Matrix

/-- Homogeneous point model with an auxiliary flag readable from
the point. No irreducibility at infinity is stipulated. -/
theorem raw_point {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hp : s < cap → ∃ (z : Y → I → ℝ) (o : Y) (t : I),
      (∀ x, z x t = 1) ∧ z o = Pi.single t 1 ∧
      (∀ x y, dist x y = ‖z x - z y‖) ∧
      (∀ P x, (g P : Square I) *ᵥ z x = z (P • x)) ∧
      FullOn p (fun a => (g (L a)).val) z)
    (hl : s < cap → LightSteps p g L)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine frame_recovery hL hm hv he hs hc hi hg ht hr ?_ hl hz
  intro h
  obtain ⟨z,o,t,ht',ho,hδ,hg',hf⟩ := hp h
  exact points o t ht' ho hδ hg' hf hv he

end Cases

end LocalTest.Masked.Descent
end
