import Coded.Sequential
import Coded.Lists
import Masked.Prefix

/-! # From prediction errors and counting to matrix products -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Step

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {n k : ℕ} {d : (Fin n → A) → D} {s ε δ : ℝ}

omit [Subsingleton M] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma report_bound (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (hd : Measurable d) :
    excess (iid p) (marks m) (d ∘ takeWord n) v ≤
      n • excess (iid p) (marks m) first v := by
  have h := measurable_marks hm
  have hw := measurable_takeWord (A := A) n
  rw [← word_total hL hm hv he n,swap_cost h (hd.comp hw) hv,swap_cost h hw hv]
  exact post_cost h hv hw (hd.comp hw) (hd.comp measurable_snd) (ae_of_all _ fun _ => rfl)

omit [Subsingleton M] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
lemma close_report (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) (hd : Measurable d)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hε : 0 < ε) (hk : (k:ℝ) ≤ n*ε)
    (hsmall : entropy (iid p) v (d ∘ takeWord n) ≤ n • ENNReal.ofReal (ε/2))
    (hlarge : n • ENNReal.ofReal s ≤ entropy (iid p) (marks m) (d ∘ takeWord n) +
      n • ENNReal.ofReal (ε/2)) :
    Coarse p m d v s ε k := by
  have hw := hd.comp (measurable_takeWord n)
  have ht := measurable_marks hm
  have hu := report_bound hL hm hv he hd
  rw [hi] at hu
  have hb := entropy_refine (μ := iid p) ht hv hw
  rw [swap_cost ht hv hw] at hb
  have h1 := (decrease hv hw (ht.prodMk hv) measurable_snd (ae_of_all _ fun _ => rfl)).trans hsmall
  refine ⟨hd,?_,?_,hk⟩
  · rw [hb]
    exact add_le_add hu (h1.trans (nsmul_le_nsmul_right
      (ENNReal.ofReal_le_ofReal (half_le_self hε.le)) n))
  rw [hb,add_assoc] at hlarge
  apply hlarge.trans
  apply add_le_add_right
  apply (add_le_add_left h1 _).trans
  rw [← nsmul_add,← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

end Step

section Reports

variable {A M Y : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace M] [StandardBorelSpace M] [Nonempty M] [Subsingleton M]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {v : (ℕ → A) → Y}
variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] {L : A → G}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable {D : Type*} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    {n k : ℕ} {d : (Fin n → A) → D} {s ε δ : ℝ}

/-- The inputs only involve counting finite lists and the error probability
of predicting the shifted observation from the report and the known prefix. -/
structure Description (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y)
    (d : (Fin n → A) → D) (k : ℕ) (ε δ : ℝ) : Prop where
  measurable : Measurable d
  list : ListCost.Small (iid p) v (d ∘ takeWord n) ((n:ℝ)*(ε/8))
  predict : Probe.Predicts p v (d ∘ takeWord n) n δ
  length : (k:ℝ) ≤ n * ε

theorem descriptions (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (d : (Fin n → A) → D),
      Description p v d k ε δ → Coarse p m d v s ε k := by
  have ht := measurable_marks hm
  have hu := (Probe.trivial_base (μ := iid p) ht measurable_first hv).symm.trans hi
  obtain ⟨δ,hδ,h⟩ := Probe.accuracy (D := D) ht hv (half_pos hε) hu.ge
  refine ⟨δ,hδ,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (ListCost.overhead 1 / (ε/4)))] with n hn
  intro k d hd
  have hf := hd.measurable.comp (measurable_takeWord n)
  exact close_report hL hm hv he hd.measurable hi hε hd.length
    (hd.list.rate hv hf hε hn) (h _ hf n hd.predict)

end Reports

section Inputs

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

structure ChartInputs (I : Type*) [Fintype I] [DecidableEq I]
    (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (E : Set A) (x : A) (hv : Measurable v) (u : Parameters) : Prop where
  hit : u.b ≤ 1
  dimension : 4^Fintype.card (I × I) ≤ u.D
  data : ∀ l : ℕ → ℕ, Scale.Slow l → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∀ᶠ n : ℕ in atTop,
      ∃ (k : ℕ) (d : (Fin n → A) → ℕ), Description p v d k ε δ ∧
        Reading I p L m E x d hv u k (l n)

omit [StandardBorelSpace G] [MeasurableMul₂ G] [Nonempty I] in
/-- No code entropy or information estimate is assumed here. -/
theorem ChartInputs.matrix (h : ChartInputs I p L m E x hv u)
    (hL : Measurable L) (hm : Measurable m)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s) :
    MatrixData I p L m E x hv s u := by
  refine ⟨h.hit,h.dimension,?_⟩
  intro l hl ε hε
  obtain ⟨δ,hδ,hd⟩ := descriptions (D := ℕ) hL hm hv he hi hε
  filter_upwards [h.data l hl ε δ hε hδ,hd] with n hn hn'
  obtain ⟨k,d,hc,hr⟩ := hn
  exact ⟨k,d,hn' k d hc,hr⟩

end Inputs

section Charts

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

theorem ChartInputs.prefix_upper (h : ChartInputs I p L m E x hv u)
    (hc : ∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T)
    (hL : Measurable L) (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, entropy (iid p) (maskWord (blank E x) n) (productAt L n) ≤ n • ENNReal.ofReal (s+ε) := by
  exact (h.matrix hL hm he hi).prefix_upper hc hL hm hf hx he hi hs hε

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

/-- From a metric forecast, a count of local candidates, a short horizon
and tests in signed matrix coordinates to the rate and the whole tail. -/
theorem chart_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Late p L m v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (chart : A → X)
    (tests : s < cap → ∀ᵐ a ∂p, ∃ n,
      Gap p (record p hL hv.1 (measurable_takeWord n)) chart a)
    (codes : s < cap → (∃ T : Set A, T.Countable ∧ ∀ᵐ a ∂p, a ∈ T) →
      ∀ E : Set A, E.Finite → E.Nonempty → (∀ a ∈ E, 0 < p {a}) →
        ∃ x ∈ E, ∃ u : Parameters, ChartInputs I p L m E x hv.1 u) :
    ENNReal.ofReal s = min (rate p L m) (ENNReal.ofReal cap) ∧
    (rate p L m ≤ ENNReal.ofReal cap →
      ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E) := by
  refine matrix_recovery (I := I) hL hm hv he hs hc hi chart tests ?_
  intro hdef hcnt E hf hn hp
  obtain ⟨x,hx,u,h⟩ := codes hdef hcnt E hf hn hp
  exact ⟨x,hx,u,h.matrix hL hm he hi⟩

end Charts

end LocalTest.Masked
end
