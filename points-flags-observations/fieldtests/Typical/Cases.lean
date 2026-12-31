import Typical.Steps

/-! # Single-step criteria for flag and point observations -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Propagate

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A I G : Type*} [MeasurableSpace A] [Fintype I] [LinearOrder I]
    [Group G] {g : G → Basis I} {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G}
open Matrix
variable {F : (ℕ → A) → Basis I}
theorem Upper.mul {P Q : Square I} (h : Upper P) (g : Upper Q) : Upper (P * Q) := by
  intro i j h'
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rcases lt_or_ge k i with hk|hk
  · rw [h i k hk,zero_mul]
  rw [g k j (h'.trans_le hk),mul_zero]

theorem lift_product (hg : Lifts g) (a b : G) (U V W : Basis I)
    (h : Upper (V⁻¹ * g a * U : Basis I).val)
    (k : Upper (U⁻¹ * g b * W : Basis I).val) :
    Upper (V⁻¹ * g (a*b) * W : Basis I).val := by
  have hh := h.mul k
  have he : (V⁻¹*g a*U)*(U⁻¹*g b*W) = V⁻¹*(g a*g b)*W := by
    simp only [_root_.mul_assoc,mul_inv_cancel_left]
  rw [← Units.val_mul,he,Units.val_mul,Units.val_mul,Units.val_mul] at hh
  rw [Units.val_mul,Units.val_mul]
  rcases hg.mul a b with hp|hp
  · rwa [hp]
  rw [hp,mul_neg,neg_mul]
  exact fun i j hj => by rw [neg_apply,hh _ _ hj,neg_zero]

/-- The single-step triangular condition propagates through arbitrary
choices of the signs of word lifts. -/
theorem propagate (hg : Lifts g)
    (h : ∀ᵐ w ∂iid p, Upper ((F w)⁻¹ * g (L (w 0)) * F (tailSeq 1 w) : Basis I).val)
    (n : ℕ) : ∀ᵐ w ∂iid p, Upper (triangle (Walk g L) F n w).val := by
  induction n with
  | zero =>
    filter_upwards with w
    have he : tailSeq 0 w = w := by funext i; simp [tailSeq]
    simp only [triangle,Walk,Function.comp_apply,position,List.ofFn_zero,
      List.prod_nil,hg.one,he,mul_one,inv_mul_cancel,Units.val_one]
    intro i j h'
    rw [Matrix.one_apply,if_neg h'.ne']
  | succ n ih =>
    filter_upwards [ih,(shift_law p n).quasiMeasurePreserving.ae h] with w hw hx
    have he : tailSeq 1 (tailSeq n w) = tailSeq (n+1) w := by
      funext i
      simp only [tailSeq]
      congr 1
      omega
    rw [he] at hx
    unfold triangle Walk
    rw [Function.comp_apply,shift_take]
    have ha : position L (takeWord 1 (tailSeq n w)) = L (tailSeq n w 0) := by
      simp [position,takeWord]
    rw [ha]
    exact lift_product hg _ _ _ _ _ hw hx

end Propagate

section Support

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
variable {A I G : Type*} [MeasurableSpace A] [Fintype I] [LinearOrder I]
    [Group G] {g : G → Basis I} {p : Measure A} [IsProbabilityMeasure p]
    {L : A → G}
open Matrix
variable {F : (ℕ → A) → Basis I}
/-- Single-step input, allowing reducibility away from the actual
lifted readings. Appropriate also for homogeneous affine frames. -/
structure Carries (p : Measure A) [IsProbabilityMeasure p] (g : G → Basis I)
    (L : A → G) (F : (ℕ → A) → Basis I) : Prop where
  frame : BorelFrame F
  step : ∀ᵐ w ∂iid p, Upper ((F w)⁻¹ * g (L (w 0)) * F (tailSeq 1 w) : Basis I).val
  full : ∀ i, FullOn p (fun a => compound (level i) (g (L a)).val)
    (fun w => plucker (F w) (initial i))

theorem Carries.adapted (h : Carries p g L F) (hg : Lifts g) :
    Adapted p (Walk g L) F := by
  refine ⟨h.frame,propagate hg h.step,?_⟩
  intro i
  have he : ∀ᵐ w ∂iid p, ∃ c : ℝ,
      compound (level i) (g (L (w 0))).val *ᵥ plucker (F (tailSeq 1 w)) (initial i) =
        c • plucker (F w) (initial i) := by
    filter_upwards [h.step] with w hw
    exact ⟨_,wedge_value _ _ _ i hw⟩
  simpa using (h.full i).spans (v := id) measurable_id he

variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [MulAction G Y]
    {v : (ℕ → A) → Y} {R : Y → Basis I}

theorem carries_of_planes (hr : BorelFrame R)
    (hp : ∀ i, Plane p L g R (initial i))
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    Carries p g L (R ∘ v) := by
  refine ⟨fun i j => (hr i j).comp hv,?_,?_⟩
  · filter_upwards [he] with w hw
    simp only [Function.comp_apply,hw]
    exact upper_of_preserve fun i => (hp i).block _ _
  rintro i W ⟨w,hw⟩ hh
  refine ((hp i).irreducible W hh).resolve_left ?_
  intro hz
  rw [hz,Submodule.mem_bot] at hw
  exact plucker_ne _ _ hw

end Support

section Carried

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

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
/-- Recovery from a one-step triangular frame read from the
observation. Countable support is derived on the strict deficit. -/
theorem carried_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T) (hin : InjOn L T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hl : s < cap → LightSteps p g L)
    (hz : s < cap → ∃ (F : (ℕ → A) → Basis I) (R : Y → Basis I),
      Carries p g L F ∧ ∀ᵐ w ∂iid p, F w = R (v w)) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine chart_recovery (I := I) hL hm (delayed m hv he) he hs hc hi (coords g L) ?_ ?_
  · intro h
    obtain ⟨k,hk⟩ := (hr h).local_gap hg hin ht hL
    exact hk.mono fun x hx => ⟨k,hx⟩
  intro h hcnt E hf hn _
  obtain ⟨T',hT',ht'⟩ := hcnt
  obtain ⟨x,hx⟩ := hn
  have h' := (hr h).restrict (show T' ∩ T ⊆ T from inter_subset_right)
  obtain ⟨F,R,hf',hr'⟩ := hz h
  have htr := (hf'.adapted hg).tracking hT' ht' hr' ((hl h).budget hg)
  exact ⟨x,hx,u,charts h' hg (hT'.mono inter_subset_left) (ht'.and ht)
    hL he (hd h) hs hi htr hm hf hx⟩

end Carried

section Cases

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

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
theorem flag_recovery [CompactSpace Y] {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T) (hin : InjOn L T)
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
  refine carried_recovery hL hm hv he hs hc hi hg ht hin hr ?_ hl ?_
  · intro h
    obtain ⟨R,_,hf,hsep⟩ := hp h
    exact flags (k := level) initial hf hsep hv he
  intro h
  obtain ⟨R,hR,hf,_⟩ := hp h
  exact ⟨R ∘ v,R,carries_of_planes hR hf hv he,ae_of_all _ fun _ => rfl⟩

open Matrix

/-- Homogeneous point model with an auxiliary flag readable from
the point. No irreducibility at infinity is stipulated. -/
theorem point_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T) (hin : InjOn L T)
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
  refine carried_recovery hL hm hv he hs hc hi hg ht hin hr ?_ hl hz
  intro h
  obtain ⟨z,o,t,ht',ho,hδ,hg',hf⟩ := hp h
  exact points o t ht' ho hδ hg' hf hv he

end Cases

end LocalTest.Masked.Typical
end
