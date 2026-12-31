import Sensitivity.Upper

/-! # Exact product entropy and the tail without a moment condition -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Recovery

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {u : Parameters}
    {g : G → Basis I} {T : Set A}
    {F : (ℕ → A) → Basis I} {R : Y → Basis I}
/-- From the annular tests to exact products, assuming a readable
adapted frame. No integrability or growth bound on the matrices
and no finite entropy of the raw labels or actual increments. -/
theorem moment_free {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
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
    refine dimension_and_recovery measurable_id hr' (delayed r hy he') he' hs hc hi' ?_
    intro h
    obtain ⟨u',hu⟩ := ha h
    obtain ⟨k,hk⟩ := hu.local_gap hg (Set.injOn_id _) ht' measurable_id
    have step := step_of_finite measurable_id hr' hy he' (hi'.trans_ne ENNReal.ofReal_ne_top)
    have hcnt := windows measurable_id hy he' step (coords g id)
      (hk.mono fun _ hx => ⟨k,hx⟩)
    refine ⟨hcnt,?_⟩
    obtain ⟨S,hS,hS'⟩ := hcnt
    have ht'' := hu.restrict (show S ∩ L '' T ⊆ L '' T from inter_subset_right)
    obtain ⟨F,R,hf',hrF⟩ := hz h
    have hx : ∀ᵐ w ∂iid p, F w = (R ∘ y) (steps L w) := by
      filter_upwards [h',hrF] with w hw hw'
      rw [hw',hw]
      rfl
    obtain ⟨d,hdF,heD⟩ := adapted_step hq hx (hf'.adapted hg)
    intro E hf hn _ ε hε
    obtain ⟨x,hx⟩ := hn
    have hw := masked_word ht'' hg (hS.mono inter_subset_left) (hS'.and ht')
      measurable_id hr' he' hi' (hd' h) hdF (R := R) heD hs hf hx hε
    obtain ⟨n,hn',hw'⟩ := ((eventually_gt_atTop 0).and hw).exists
    exact ⟨x,hx,n,hn',hw'⟩
  rw [rate_eq hq hm hr']
  exact ⟨hh.1,fun h => lift_events hq hm hr' (fun _ => Subsingleton.elim _ _)
    (delayed m hv he) h' (hh.2 h)⟩

end Recovery

section Cases

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
variable [StandardBorelSpace G] [MeasurableMul₂ G]
    {t : A → A} {n k : ℕ} {d b : (Fin n → A) → ℕ}
    {s ε : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {I : Type*} [Fintype I] [LinearOrder I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {u : Parameters}
    {g : G → Basis I} {T : Set A}
    {F : (ℕ → A) → Basis I} {R : Y → Basis I}
/-- The physical tests may use different horizons in the same
linear budget. Neither the test transfer nor the entropy estimate
requires a moment hypothesis. -/
theorem single_frame {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  obtain ⟨u,hu⟩ := choose_tests hr
  exact moment_free hL hm hv he hs hc hi hg ht hu hd hz

/-- Full flag model on a compact observation space. The same
planes witness tight alignment and deterministic prediction. -/
theorem single_flag [CompactSpace Y] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hp : s < cap → ∃ R : Y → Basis I, BorelFrame R ∧
      (∀ i, Plane p L g R (initial i)) ∧
      ∀ x y : Y, (∀ r i j,
        normal (R x) (initial r) i * normal (R x) (initial r) j =
        normal (R y) (initial r) i * normal (R y) (initial r) j) → x = y) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine single_frame hL hm hv he hs hc hi hg ht hr ?_ ?_
  · intro h
    obtain ⟨R,_,hf,hsep⟩ := hp h
    exact flags (k := level) initial hf hsep hv he
  intro h
  obtain ⟨R,hR,hf,_⟩ := hp h
  exact ⟨R ∘ v,R,carries_of_planes hR hf hv he,ae_of_all _ fun _ => rfl⟩

open Matrix

/-- Homogeneous point model with an auxiliary flag readable from
the point. No irreducibility at infinity is stipulated. -/
theorem single_point {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T)
    (hr : s < cap → ∃ w : Window, Physical g p L T hv w)
    (hp : s < cap → ∃ (z : Y → I → ℝ) (o : Y) (t : I),
      (∀ x, z x t = 1) ∧ z o = Pi.single t 1 ∧
      (∀ x y, dist x y = ‖z x - z y‖) ∧
      (∀ P x, (g P : Square I) *ᵥ z x = z (P • x)) ∧
      FullOn p (fun a => (g (L a)).val) z)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine single_frame hL hm hv he hs hc hi hg ht hr ?_ hz
  intro h
  obtain ⟨z,o,t,ht',ho,hδ,hg',hf⟩ := hp h
  exact points o t ht' ho hδ hg' hf hv he

end Cases

end LocalTest.Masked.Sensitivity
end
