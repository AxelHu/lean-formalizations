import DivergenceProbes
import ConditionalGains
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import GrowthRates

/-! ### IncrementProbes -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail
open KLTest

variable {X : Type*} [m : MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℕ → Type*} [mB : ∀ n, MeasurableSpace (B n)] {c : ∀ n, X → B n}

/-- Uniformly bounded probes of a growing observation approximate any
bounded test measurable with respect to the limiting observations. -/
lemma project (P : Measure X) [IsFiniteMeasure P] [Nonempty X]
    (F : Filtration ℕ m) (hc : ∀ n, F n = (mB n).comap (c n))
    (hlim : (⨆ n, F n) = m)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ r : ∀ n, B n → ℝ, (∀ n, Measurable (r n)) ∧
      (∀ n t, |r n t| ≤ C) ∧
      ∀ᵐ x ∂P, Tendsto (fun n ↦ r n (c n x)) atTop (𝓝 (f x)) := by
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by simpa using hC x)
  have h : StronglyMeasurable[⨆ n, F n] f := hf.stronglyMeasurable.mono hlim.ge
  have hseq := hi.tendsto_ae_condExp (ℱ := F) h
  have hm (n) : Measurable[(mB n).comap (c n)] (P[f | F n]) := by
    rw [← hc n]
    exact stronglyMeasurable_condExp.measurable
  choose u hu he using fun n ↦ (hm n).exists_eq_measurable_comp
  let r := fun n t ↦ max (-C) (min C (u n t))
  refine ⟨r, fun n ↦ measurable_const.max (measurable_const.min (hu n)), ?_,?_⟩
  · intro n t
    have hc0 : 0 ≤ C := (abs_nonneg (f (Classical.arbitrary X))).trans (hC _)
    exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_nonpos.mpr hc0 |>.trans hc0)
      (min_le_left _ _)⟩
  filter_upwards [hseq] with x hx
  have ht : Tendsto (fun n ↦ u n (c n x)) atTop (𝓝 (f x)) := by
    simpa only [he,Function.comp_apply] using hx
  obtain ⟨hl,hh⟩ := abs_le.mp (hC x)
  have hm' := tendsto_const_nhds (x := -C) |>.max
    ((tendsto_const_nhds (x := C)).min ht)
  rwa [min_eq_right hh,max_eq_right hl] at hm'

end FlagRecovery.Increments
end

/-! ### IncrementBoundedLimit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail
open KLTest

variable {X : Type*} [m : MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℕ → Type*} [mB : ∀ n, MeasurableSpace (B n)] {c : ∀ n, X → B n}

lemma bounds_limit {r : ℕ → X → ℝ} {f : X → ℝ} {C b : ℝ}
    (hr : ∀ n, Measurable (r n)) (hk : ∀ n x, |r n x| ≤ C)
    (ht : ∀ᵐ x ∂(P + Q), Tendsto (fun n ↦ r n x) atTop (𝓝 (f x)))
    (h : ∀ n, (∫ x, r n x ∂P) + 1 ≤ b + ∫ x, exp (r n x) ∂Q) :
    (∫ x, f x ∂P) + 1 ≤ b + ∫ x, exp (f x) ∂Q := by
  obtain ⟨hp,hq⟩ := ae_add_measure_iff.mp ht
  have h1 : Tendsto (fun n ↦ ∫ x, r n x ∂P) atTop (𝓝 (∫ x, f x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hr n).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun x ↦ by simpa using hk n x
    exact hp
  have h2 : Tendsto (fun n ↦ ∫ x, exp (r n x) ∂Q) atTop (𝓝 (∫ x, exp (f x) ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ exp C)
      (fun n ↦ (hr n).exp.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hk n x))
    exact hq.mono fun _ hx ↦ hx.rexp
  exact le_of_tendsto_of_tendsto (h1.add_const 1) (h2.const_add b) (Eventually.of_forall h)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma read_probe {Y : Type*} [MeasurableSpace Y] {u : X → Y} (hu : Measurable u)
    {b : ℝ} (h : Bounds (P.map u) (Q.map u) b)
    (r : Y → ℝ) (hr : Measurable r) (C : ℝ) (hC : ∀ y, |r y| ≤ C) :
    (∫ x, r (u x) ∂P) + 1 ≤ b + ∫ x, exp (r (u x)) ∂Q := by
  have e := h r hr C hC
  rw [integral_map hu.aemeasurable hr.aestronglyMeasurable,
      integral_map hu.aemeasurable hr.exp.aestronglyMeasurable] at e
  exact e

end FlagRecovery.Increments
end

/-! ### IncrementExhaust -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail
open KLTest

variable {X : Type*} [m : MeasurableSpace X] {P Q : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℕ → Type*} [mB : ∀ n, MeasurableSpace (B n)] {c : ∀ n, X → B n}

/-- A bound on a nested exhaustive family of observations is a
bound on the full KL divergence, allowing singular measures. -/
theorem exhaustive [Nonempty X] (hc : ∀ n, Measurable (c n))
    (hm : Monotone (fun n ↦ (mB n).comap (c n)))
    (he : m ≤ ⨆ n, (mB n).comap (c n)) {b : ℝ≥0∞}
    (h : ∀ n, klDiv (P.map (c n)) (Q.map (c n)) ≤ b) :
    klDiv P Q ≤ b := by
  by_cases hb : b = ∞
  · exact hb ▸ le_top
  let F : Filtration ℕ m :=
    ⟨fun n ↦ (mB n).comap (c n),hm,fun n ↦ (hc n).comap_le⟩
  have hF : (⨆ n, F n) = m := le_antisymm (iSup_le F.le) he
  suffices Bounds P Q b.toReal by simpa [ENNReal.ofReal_toReal hb] using this.div_le
  intro f hf C hC
  obtain ⟨r,hr,hK,ht⟩ := project (P+Q) F (c := c) (fun _ ↦ rfl) hF hf hC
  refine bounds_limit (r := fun n x ↦ r n (c n x)) (fun n ↦ (hr n).comp (hc n))
    (fun n x ↦ hK n (c n x)) ht ?_
  intro n
  haveI : IsProbabilityMeasure (P.map (c n)) :=
    Measure.isProbabilityMeasure_map (hc n).aemeasurable
  haveI : IsProbabilityMeasure (Q.map (c n)) :=
    Measure.isProbabilityMeasure_map (hc n).aemeasurable
  have hu : Bounds (P.map (c n)) (Q.map (c n)) b.toReal :=
    KLTest.upper ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hb]; exact h n)
  exact read_probe (hc n) hu (r n) (hr n) C (hK n)

end FlagRecovery.Increments
end

/-! ### IncrementGlimpse -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]

def glimpse (n : ℕ) (x : (Y × (ℕ → A)) × Z) := ((x.1.1,takeWord n x.1.2),x.2)

lemma glimpse_map (n : ℕ) : Measurable (glimpse (A := A) (Y := Y) (Z := Z) n) :=
  (measurable_fst.fst.prodMk ((measurable_takeWord n).comp measurable_fst.snd)).prodMk
    measurable_snd

abbrev news (Y A Z : Type*) [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z] (n : ℕ) :=
  MeasurableSpace.comap (glimpse (Y := Y) (A := A) (Z := Z) n) inferInstance

theorem grows : Monotone (news Y A Z) := by
  intro i j h
  apply Measurable.comap_le
  let s := fun x : ((Y × (Fin j → A)) × Z) ↦
    ((x.1.1,fun k : Fin i ↦ x.1.2 (k.castLE h)),x.2)
  have hs : Measurable s := (measurable_fst.fst.prodMk
    (measurable_pi_lambda _ fun k ↦ (measurable_pi_apply _).comp measurable_fst.snd)).prodMk
      measurable_snd
  exact hs.comp (comap_measurable (glimpse j))

theorem reveals : (inferInstance : MeasurableSpace ((Y × (ℕ → A)) × Z)) ≤
    ⨆ n, news Y A Z n := by
  let m := ⨆ n, news Y A Z n
  have h (n : ℕ) : Measurable[m] (glimpse (A := A) (Y := Y) (Z := Z) n) :=
    (comap_measurable (glimpse n)).mono (le_iSup (news Y A Z) n) le_rfl
  have hw : Measurable[m] (fun x : (Y × (ℕ → A)) × Z ↦ x.1.2) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (Fin.last i)).comp (h (i+1)).fst.snd
  have hi : Measurable[m, Prod.instMeasurableSpace] (id : (Y × (ℕ → A)) × Z → _) :=
    ((h 0).fst.fst.prodMk hw).prodMk (h 0).snd
  exact fun _ hs ↦ hi hs

end FlagRecovery.Increments
end

/-! ### IncrementSequence -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

omit [StandardBorelSpace A] [StandardBorelSpace Y] in
lemma sequence_bound {w : Ω → (ℕ → A)}
    (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    {b : ℝ≥0∞} (h : ∀ n, excess μ v (takeWord n ∘ w) g ≤ b) :
    excess μ v w g ≤ b := by
  let κ := posterior μ v g
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hv.prodMk hw).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ((hv.prodMk hw).prodMk hg).aemeasurable
  unfold excess
  refine exhaustive (B := fun n ↦ (Y × (Fin n → A)) × Z) (c := glimpse) glimpse_map
    grows reveals (fun n ↦ ?_)
  let r := fun p : Y × (ℕ → A) ↦ (p.1, takeWord n p.2)
  have hr : Measurable r := measurable_fst.prodMk ((measurable_takeWord n).comp measurable_snd)
  have he := change_record (μ.map fun u ↦ (v u,w u))
    (κ.comap (Prod.fst : Y × (Fin n → A) → Y) measurable_fst) hr
  have eq : (κ.comap (Prod.fst : Y × (Fin n → A) → Y) measurable_fst).comap r hr =
      κ.comap Prod.fst measurable_fst := rfl
  rw [eq, Measure.map_map hr (hv.prodMk hw)] at he
  rw [Measure.map_map (glimpse_map n) ((hv.prodMk hw).prodMk hg)]
  refine le_trans ?_ (h n)
  unfold excess
  exact (congrArg (fun M ↦ klDiv (μ.map fun x ↦ ((v x,takeWord n (w x)),g x)) M) he).le

end FlagRecovery.Increments
end

/-! ### IncrementEntropy -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {Ω A Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
    [Nonempty Y] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Ω → Y} {a : Ω → A} {g : Ω → Z} {T : Ω → Ω}

/-- The entropy of a target coded by a sequence is the supremum
of the conditional informations of its finite prefixes. -/
theorem entropy_words {w : Ω → (ℕ → A)}
    (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    {G : Y × (ℕ → A) → Z} (hG : Measurable G)
    (he : ∀ᵐ x ∂μ, G (v x,w x) = g x) :
    entropy μ v g = ⨆ n, excess μ v (takeWord n ∘ w) g := by
  apply le_antisymm
  · have h := sequence_bound (μ := μ) hv hw hg
      (fun n ↦ le_iSup (fun j ↦ excess μ v (takeWord j ∘ w) g) n)
    rw [swap_cost hv hw hg] at h
    exact (post_cost hv hg hw hg hG he).trans h
  refine iSup_le fun n ↦ ?_
  have hp := entropy_refine (μ := μ) hv ((measurable_takeWord n).comp hw) hg
  rw [hp]
  exact le_add_right le_rfl

lemma zero_of_words {u C : ℝ≥0∞} (hc : C ≠ ∞) (h : ∀ n : ℕ, n • u ≤ C) :
    u = 0 := by
  have hf : u ≠ ∞ := ne_top_of_le_ne_top hc (by simpa using h 1)
  by_contra hn
  obtain ⟨n,ht⟩ := exists_nat_gt (C.toReal / u.toReal)
  have hl := (div_lt_iff₀ (ENNReal.toReal_pos hn hf)).mp ht
  have hu := ENNReal.toReal_mono hc (h n)
  rw [nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast] at hu
  exact hl.not_ge hu

end FlagRecovery.Increments
end

/-! ### IncrementFinite -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.Polygon FlagRecovery.Barrier.Address

variable {Y A G Z : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace G] [MeasurableSpace Z]
    [Monoid G] [MulAction G Z] [MeasurableSMul₂ G Z]
    {p : Measure A} [IsProbabilityMeasure p] {L : A → G}

variable [MeasurableMul₂ G]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace Z] [Nonempty Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}


open FlagRecovery.PositionTail

variable (K : Rank G Z) {k : ℕ}

include K in
theorem finite_entropy (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) :
    floorInfo p v g = 0 ↔ entropy (iid p) v g ≠ ∞ := by
  have eq : entropy (iid p) v g = ⨆ n, excess (iid p) v (takeWord n) g := by
    exact entropy_words D.observable measurable_id hg (G := g ∘ Prod.snd)
      (hg.comp measurable_snd) (ae_of_all _ fun _ ↦ rfl)
  obtain ⟨k,m,_,hw,h⟩ := linear_growth K D hL hg he hi
  constructor
  · intro h₀
    have he' : entropy (iid p) v g ≤ spent p v g * (m / (1 - waiting K p L k m)) := by
      rw [eq]
      refine iSup_le fun n ↦ ?_
      simpa [h₀] using (h n).2
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hi ?_) he'
    exact ENNReal.div_ne_top (by finiteness) (tsub_pos_iff_lt.mpr hw).ne'
  intro hf
  apply zero_of_words hf
  intro n
  rw [eq]
  exact (h n).1.trans (le_iSup (fun j ↦ excess (iid p) v (takeWord j) g) n)

theorem entropy_budget (D : Record (iid p) v (tailSeq 1) (fun w ↦ w 0))
    (hL : Measurable L) (hg : Measurable g)
    (he : ∀ᵐ w ∂iid p, g w = L (w 0) • g (tailSeq 1 w))
    (hi : spent p v g ≠ ∞) (h₀ : floorInfo p v g = 0) :
    ∃ k m, 0 < m ∧ waiting K p L k m < 1 ∧
      entropy (iid p) v g ≤ spent p v g * (m / (1-waiting K p L k m)) := by
  obtain ⟨k,m,hm,hw,h⟩ := linear_growth K D hL hg he hi
  refine ⟨k,m,hm,hw,?_⟩
  rw [entropy_words D.observable measurable_id hg (G := g ∘ Prod.snd)
    (hg.comp measurable_snd) (ae_of_all _ fun _ ↦ rfl)]
  exact iSup_le fun n ↦ by simpa [h₀] using (h n).2

end FlagRecovery.Increments
end
