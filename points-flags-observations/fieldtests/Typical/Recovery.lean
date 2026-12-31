import Typical.Repair

/-! # Recovery with subexponential tracking in probability -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Typical

section Tuning

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
/-- The coarse precision is set first. The finite mask determines
the permitted tail mass. The probability of a bad reference is
chosen last and can be arbitrarily small. -/
theorem tune {s H ε δ : ℝ} (hs : 0 ≤ s) (hh : 0 < H) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ β K σ : ℝ, 0 < β ∧ β < K ∧ 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      n * β < n * K ∧ ∀ e t : ℝ, e ≤ σ →
        t ≤ e+(n*s+log 2)/(n*K-n*β) → t ≤ δ/2 ∧
        n*β+2 + e*(n*K) + t*(n*H) ≤ n*(ε/8) := by
  let β := ε/32
  have hβ : 0 < β := by unfold β; positivity
  let r := min (δ/2) (β/H)
  have hr : 0 < r := by unfold r; positivity
  let K := β + (s+log 2)/(r/2)
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hk : β < K := lt_add_of_pos_right _ (by positivity)
  have hk' := hβ.trans hk
  let σ := min (r/2) (β/K)
  refine ⟨β,K,σ,hβ,hk,by unfold σ; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/β))] with n hn hn'
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 2 ≤ (n:ℝ)*β := (div_le_iff₀ hβ).mp hn'
  have hp : 0 < (n:ℝ) := by linarith
  have hd := mul_lt_mul_of_pos_left hk hp
  refine ⟨hd,?_⟩
  intro e t he ht
  have hq : (n*s+log 2)/(n*K-n*β) ≤ r/2 := by
    apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
    calc
      _ ≤ (n:ℝ)*(s+log 2) := by nlinarith
      _ = _ := by unfold K; field_simp; ring
  have hm : t ≤ r := by
    have ho := he.trans (min_le_left _ _)
    linarith
  refine ⟨hm.trans (min_le_left _ _),?_⟩
  have hk₁ := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hk').mp (he.trans (min_le_right _ _))) hp.le
  have hk₂ := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hh).mp (hm.trans (min_le_right _ _))) hp.le
  have hq' : ε/8 = 4*β := by unfold β; ring
  rw [hq']
  linarith

end Tuning

section Tracking

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {Ω I Y : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {μ : Measure Ω} {v : Ω → Y}
    {a : ℕ → ℝ} {l : ℕ → ℕ} {C β σ : ℝ}
/-- Subexponential tracking in probability. Integer tags are optional
and may themselves be of subexponential size. Neither tail moments
nor a convergence rate are part of this predicate. -/
def Tracked (μ : Measure Ω) (v : Ω → Y) (X : ℕ → Ω → Basis I) : Prop :=
  ∀ ε σ : ℝ, 0 < ε → 0 < σ → ∀ᶠ n : ℕ in atTop,
    ∃ (U : Set Ω) (j : Ω → I → ℤ) (Z : Y → (I → ℤ) → Basis I),
      MeasurableSet U ∧ μ.real Uᶜ ≤ σ ∧
      ∀ w ∈ U, (∀ i, |(j w i : ℝ)| ≤ exp (n*ε)) ∧ Fits (exp (n*ε)) (Z (v w) (j w)) (X n w)

omit [DecidableEq I] in
theorem mesh (I : Type*) [Fintype I] (hl : Scale.Slow l) (hc : 0 < C)
    (ha : ∀ j, 1 ≤ a j) (hk : ∀ j, log (a j) ≤ C*(j+1:ℝ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, 2 ≤ exp (n*ε) ∧
      Atlas.compare I ≤ exp (n*ε) ∧ a (l n) ≤ exp (n*ε) := by
  let b := 2 + Atlas.compare I + C
  have hi : 0 ≤ Atlas.compare I := by unfold Atlas.compare; positivity
  filter_upwards [hl.2 (ε/2/C) (by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (b/(ε/2)))] with n hn hn'
  rw [mul_div_assoc',le_div_iff₀ hc] at hn
  have hb := (div_le_iff₀ (half_pos hε)).mp hn'
  unfold b at hb
  have he := add_one_le_exp (n*ε)
  refine ⟨by linarith,by linarith,?_⟩
  apply (log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (ha _))).mp
  linarith [hk (l n)]

theorem Tracked.lists {X : ℕ → Ω → Basis I} (ht : Tracked μ v X) (W : ℕ → Type*)
    (hl : Scale.Slow l) (hc : 0 < C) (ha : ∀ j, 1 ≤ a j)
    (hk : ∀ j, log (a j) ≤ C*(j+1:ℝ)) (hb : 0 < β) (hs : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Ω → W n) (g : W n → Basis I) (S : Set (W n)),
      X n = g ∘ f → MeasurableSet (f ⁻¹' S) → (∀ᵐ w ∂μ, f w ∈ S) →
      ∀ r : Survey g S (a (l n)), ∃ U : Set Ω, MeasurableSet U ∧ μ.real Uᶜ ≤ σ ∧
        Short U (r.report ∘ f) v (n*β) := by
  let ε := β / price I
  have hp := price_pos I
  have he : 0 < ε := div_pos hb hp
  filter_upwards [mesh I hl hc ha hk he,ht ε σ he hs] with n hn hx
  intro f g S hfg hS hf r
  obtain ⟨U,t,Z,hU,hu,hz⟩ := hx
  refine ⟨U ∩ f ⁻¹' S,hU.inter hS,?_,?_⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) hu
    filter_upwards [hf] with w hw
    change (w ∉ U ∩ f ⁻¹' S) = (w ∉ U)
    simp [hw]
  intro y
  let V := {w | w ∈ U ∩ f ⁻¹' S ∧ v w = y}
  obtain ⟨F,hF,hf'⟩ := r.count (ha _) hn.1 hn.2.2 hn.2.1 f t (Z y) V
    (fun _ hw => hw.1.2) (fun w hw => (hz w hw.1.1).1) (by
      intro w hw
      rw [← hw.2]
      have hh := (hz w hw.1.1).2
      rw [hfg] at hh
      exact hh)
  refine ⟨F,?_,fun w hw hy => hf' w ⟨hw,hy⟩⟩
  refine (hF.trans (Atlas.cost (by positivity : 0 ≤ n * ε) hn.1)).trans_eq ?_
  congr 1
  unfold ε
  field_simp

end Tracking

section Inputs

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
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {g : G → Basis I} {T : Set A}
omit [StandardBorelSpace G] [MeasurableMul₂ G]
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem info_upper {n : ℕ} {d : (Fin n → A) → ℕ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s) (hd : Measurable d) :
    Probe.info (iid p) (d ∘ takeWord n) v ≤ ENNReal.ofReal (n*s) := by
  rw [← Probe.trivial_base (measurable_marks hm) (hd.comp (measurable_takeWord n)) hv,
    ← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← hi]
  exact report_bound hL hm hv he hd

omit [StandardBorelSpace G] [Nonempty I] in
/-- On typical labels use the original survey. For rare labels send the
hidden letters. For physical tests in masked cells, this still determines
the old report exactly. The predictor loses only the mass of rare labels. -/
theorem charts (h : Rings g p L T hv u)
    (hg : Lifts g) (hT : T.Countable) (ht : ∀ᵐ a ∂p, a ∈ T) (hL : Measurable L)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hd : Transfer g ((iid p).map v)) (hs : 0 ≤ s)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hz : Tracked (iid p) v (fun n => (g ∘ position L) ∘ takeWord n))
    (hm : Measurable m) (hf : E.Finite) (hx : x ∈ E) : ChartInputs I p L m E x hv u := by
  obtain ⟨a,k,C,hc,ha,ha',hk,hr⟩ := h.scales
  obtain ⟨H,hH,hpatch⟩ := patches hf hx
  refine ⟨h.hit,h.dimension,?_⟩
  intro l hl ε δ hε hδ
  obtain ⟨β,K,σ,hβ,hk',hσ,hq⟩ := tune hs hH hε hδ
  filter_upwards [hl.1.eventually hr,hd.predict hg hv hL he hT ht (half_pos hδ),
    hz.lists (fun n => Fin n → A) hl hc ha ha' hβ hσ,small_horizon hl hc hk hε,hq]
      with n hn hp ht' ht'' hn'
  have h₁ := words_countable hT n
  have h₂ := words_ae ht n
  obtain ⟨r⟩ := survey (ha (l n)) (g ∘ position L) h₁
  have hm' := r.measurable h₁
  have hmr := hm'.comp (measurable_takeWord n)
  obtain ⟨U,hU,hu,hlist⟩ := ht' _ _ _ rfl ((measurable_takeWord n) h₁.measurableSet) h₂ r
  obtain ⟨F,hF,hbad⟩ := hlist.cut hU hmr hv (mul_nonneg (Nat.cast_nonneg _) hs)
    (info_upper hL hm hv he hi hm') hn'.1
  obtain ⟨hr₁,hr₂⟩ := hn'.2 _ _ hu hbad
  obtain ⟨b⟩ := hpatch n r.report F
  have hp' := change_report (c := b.code ∘ takeWord n) (hp _ (ha _) r) hδ hr₁
    (fun w hw => b.same _ (not_not.mp hw))
  have h0 := h₂.mono (fun w hw => (r.valid _).mpr hw)
  have hc' := b.small (mul_nonneg (Nat.cast_nonneg _) hβ.le)
    (mul_nonneg (Nat.cast_nonneg _) (hβ.trans hk').le) hH.le hU hmr h0 hlist hF hr₂
  exact ⟨k (l n),b.code,⟨b.measurable h₁,hc',hp',ht''⟩,
    b.reading (ha _) hg hm hf h₁ h₂ (hn n)⟩

end Inputs

section Recovery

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
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {hv : Measurable v}
    {E : Set A} {x : A} {s : ℝ} {u : Parameters}
    {g : G → Basis I} {T : Set A}
/-- Scalar identity and recovery at and below capacity using only
tracking in probability on a strict deficit. The sole information bound
for the clipping argument is the finite one-letter information itself. -/
theorem tracked_recovery {s cap : ℝ}
    (hL : Measurable L) (hm : Measurable m) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hs : 0 ≤ s) (hc : s ≤ cap)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s)
    (hg : Lifts g) (ht : ∀ᵐ a ∂p, a ∈ T) (hin : InjOn L T)
    (hr : s < cap → Rings g p L T hv u)
    (hd : s < cap → Transfer g ((iid p).map v))
    (hz : s < cap → Tracked (iid p) v (fun n => (g ∘ position L) ∘ takeWord n)) :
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
  exact ⟨x,hx,u,charts h' hg (hT'.mono inter_subset_left) (ht'.and ht)
    hL he (hd h) hs hi (hz h) hm hf hx⟩

end Recovery

end LocalTest.Masked.Typical
end
