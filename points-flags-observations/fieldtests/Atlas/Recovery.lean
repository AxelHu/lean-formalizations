import Atlas.Prediction
import Atlas.Prices

/-! # From common local tests and alignment to the information formula -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Reduce

theorem decay_good (u : Parameters) :
    ∀ᶠ l : ℕ in atTop, u.first ≤ l ∧ (2:ℝ)^(-(u.γ*l)) < u.b := by
  have hlo : 0 ≤ (2:ℝ)^(-u.γ) := by positivity
  have hhi : (2:ℝ)^(-u.γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (neg_lt_zero.mpr u.decay)
  filter_upwards [eventually_ge_atTop u.first,
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlo hhi).eventually (gt_mem_nhds u.success)]
    with l hl hh
  refine ⟨hl,?_⟩
  rw [← neg_mul,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact hh

theorem small_horizon {l : ℕ → ℕ} (hl : Scale.Slow l)
    {C : ℝ} (hc : 0 < C) {k : ℕ → ℕ} (hk : ∀ j, (k j : ℝ) ≤ C*(j+1:ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (k (l n):ℝ) ≤ n * ε := by
  filter_upwards [hl.2 (ε/2/C) (by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (C/(ε/2)))] with n hn hn'
  rw [mul_div_assoc',le_div_iff₀ hc] at hn
  have hb := (div_le_iff₀ (half_pos hε)).mp hn'
  linarith [hk (l n)]

end Reduce

section Rings

variable {I A G Y M : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace Y]
    [Group G] [MeasurableSpace G] [MulAction G Y] [MeasurableSMul₂ G Y]
    {g : G → Basis I} {L : A → G} {a : ℝ} {p : Measure A} [IsProbabilityMeasure p]
    {v : (ℕ → A) → Y} {m : A → M} {E : Set A} {x : A}
    {n k l : ℕ} {u : Parameters} {hv : Measurable v} {S : Set (Fin n → A)}
    {T : Set A} {j : A}
/-- At each precision the test length and reciprocal radius are fixed before
the word length is given. Equal-length words may be compared in isolation. -/
structure Rings (g : G → Basis I) (p : Measure A) [IsProbabilityMeasure p]
    (L : A → G) (T : Set A) (hv : Measurable v) (u : Parameters) : Prop where
  hit : u.b ≤ 1
  dimension : 4^Fintype.card (I × I) ≤ u.D
  scales : ∃ (a : ℕ → ℝ) (k : ℕ → ℕ) (C : ℝ), 0 < C ∧
    (∀ l, 1 ≤ a l) ∧ (∀ l, log (a l) ≤ C*(l+1:ℝ)) ∧
    (∀ l, (k l:ℝ) ≤ C*(l+1:ℝ)) ∧ ∀ᶠ l : ℕ in atTop, ∀ n : ℕ,
      Annular g (position L '' words T n) (row p G hv (k l)) u l (a l)

omit [MeasurableSpace A] [MeasurableSpace G] in
theorem single_word (L : A → G) (hj : j ∈ T) : L j ∈ position L '' words T 1 := by
  refine ⟨fun _ => j,fun _ => hj,?_⟩
  simp [position]

def coords (g : G → Basis I) (L : A → G) (x : A) := flat (g (L x) : Square I)

/-- The local one-letter total variation gap follows from the very same
annuli.  Signs are fixed only in the coordinate map, not in products. -/
theorem Rings.local_gap [Nonempty I]
    (h : Rings g p L T hv u) (hg : Lifts g) (hi : InjOn L T)
    (ht : ∀ᵐ a ∂p, a ∈ T) (hL : Measurable L) :
    ∃ k, ∀ᵐ x ∂p, Gap p (record p hL hv (measurable_takeWord k)) (coords g L) x := by
  obtain ⟨a,k,C,_,ha,_,_,htest⟩ := h.scales
  obtain ⟨l,hr,hfirst,hb⟩ := (htest.and (decay_good u)).exists
  have hI : 2 ≤ compare I := by
    have h₁ : (1:ℝ) ≤ Fintype.card I := Nat.one_le_cast.mpr Fintype.card_pos
    unfold compare
    linarith
  have hlow : (2:ℝ)^(-(u.τ*l)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (mul_nonneg u.gap.le (Nat.cast_nonneg _)))
  refine ⟨k l,?_⟩
  filter_upwards [ht] with x hx
  obtain ⟨r,hpos,hz⟩ := zoom_ball (g (L x)) (ha l)
  refine ⟨Metric.ball (coords g L x) r,u.b-(2:ℝ)^(-(u.γ*l)),Metric.isOpen_ball,
    Metric.mem_ball_self hpos,sub_pos.mpr hb,?_⟩
  filter_upwards [ht] with y hy
  intro hd hne
  have hp : g (L y) ≠ g (L x) := fun he => hne (hi hy hx (hg.inj he))
  obtain ⟨t,hlo,hhi⟩ := zoom (mul_pos (lt_of_lt_of_le zero_lt_one (ha l))
    (rel_pos hp)) (hz _ hd)
  have hx' := single_word L hx
  obtain ⟨W,_,h₁,h₂⟩ := hr 1 t _ hx' l hfirst le_rfl
  have hs : u.b ≤ (row p G hv (k l) (L x)).real W := by
    apply h₁ _ hx'
    have hc : 0 ≤ compare I := by linarith
    rw [show rel (g (L x)) (g (L x)) = 0 by simp [rel,sep],mul_zero,mul_zero]
    positivity
  have hb' := h₂ _ (single_word L hy) (hlow.trans (by
    exact one_le_mul_of_one_le_of_one_le (by linarith) hlo.le)) (hhi.trans hI)
  refine ⟨W,?_⟩
  rw [record_apply,record_apply]
  unfold row at hs hb'
  rw [law_apply] at hs hb'
  exact sub_le_sub hs hb'

end Rings

section Join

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
    {g : G → Basis I} {T : Set A} {B : ℝ}
omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableInv G] [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace G] [MeasurableMul₂ G] [Nonempty I] in
theorem Rings.restrict (h : Rings g p L T hv u) {T' : Set A} (hs : T' ⊆ T) :
    Rings g p L T' hv u := by
  obtain ⟨a,k,C,hc,ha,hl,hk,he⟩ := h.scales
  refine ⟨h.hit,h.dimension,a,k,C,hc,ha,hl,hk,?_⟩
  filter_upwards [he] with l h'
  intro n j x hx i hi hi'
  have hs' : position L '' words T' n ⊆ position L '' words T n :=
    Set.image_mono fun _ hw t => hs (hw t)
  obtain ⟨W,hW,h₁,h₂⟩ := h' n j x (hs' hx) i hi hi'
  exact ⟨W,hW,fun y hy => h₁ y (hs' hy),fun y hy => h₂ y (hs' hy)⟩

omit [StandardBorelSpace M] [Nonempty M] [Subsingleton M] [StandardBorelSpace Y]
    [MeasurableInv G] [StandardBorelSpace G] [Nonempty I] in
/-- The same report handles the list, prediction and tests, before choosing
the rare-letter mask. -/
theorem Rings.charts (h : Rings g p L T hv u)
    (hg : Lifts g) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) (hL : Measurable L)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hd : Transfer g ((iid p).map v))
    (hz : ∀ᶠ n : ℕ in atTop, Moments (iid p) v ((g ∘ position L) ∘ takeWord n) n B)
    (hm : Measurable m) (hf : E.Finite) (x : A) : ChartInputs I p L m E x hv u := by
  obtain ⟨a,k,C,hc,ha,ha',hk,hr⟩ := h.scales
  refine ⟨h.hit,h.dimension,?_⟩
  intro l hl ε δ hε hδ
  filter_upwards [hl.1.eventually hr,hd.predict hg hv hL he hT ht hδ,
    small_cost I hl hc ha' B (div_pos hε (by norm_num : (0:ℝ) < 8)),
    small_horizon hl hc hk hε,hz] with n hn hn' hc' ht' hz'
  have h₁ := words_countable hT n
  have h₂ := words_ae ht n
  obtain ⟨r⟩ := survey (ha (l n)) (g ∘ position L) h₁
  exact ⟨k (l n),r.report,⟨r.measurable h₁,r.small (ha _) h₂ hz' hc',hn' _ (ha _) r,ht'⟩,
    r.reading (ha _) hg hm hf h₁ h₂ (hn n)⟩

end Join

section Recovery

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
    {g : G → Basis I} {T : Set A} {B : ℝ}
/-- The scalar rate and all position-tail events, including the endpoint.
No report, list size estimate, forecasts, separate one-letter test,
countability of the source or delayed measurability are assumed. -/
theorem rings_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T) (hin : InjOn L T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : s < cap → ∀ᶠ n : ℕ in atTop,
      Moments (iid p) v ((g ∘ position L) ∘ takeWord n) n B) :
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
  exact ⟨x,hx,u,h'.charts hg (hT'.mono inter_subset_left) (ht'.and ht)
    hL he (hd h) (hz h) hm hf x⟩

end Recovery

end LocalTest.Masked.Atlas
end
