import MaskReferences
import DivergenceProbes
import WalkInformation
import BoundaryCriteria

/-! ### MaskProbe -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

variable [StandardBorelSpace M] [StandardBorelSpace T] [StandardBorelSpace Y] [Nonempty Y]

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [StandardBorelSpace Y]
  [Nonempty Y] in
lemma report_measurable (hm : Measurable m) (hv : Measurable v) : Measurable (report m v) :=
  (visible_measurable hm hv).prodMk measurable_first

lemma probe_bound
    (hm : Measurable m) (ht : Measurable t) {s : Set A} (hs : MeasurableSet s)
    (hc : SimpleOff m t s) (hv : Measurable v)
    {f : ((ℕ → M) × Y) × A → ℝ} (hf : Measurable f)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) {b : ℝ} (hb : 0 ≤ b)
    (hi : excess (iid p) (marks (augment m t)) first v ≤ ENNReal.ofReal b) :
    (∫ x, f x ∂(iid p).map (report m v)) + 1 ≤
      b + (∫ x, exp (f x) ∂reference p m v) + 2 * exp K * p.real s := by
  have hm' := measurable_augment hm ht
  rw [cost p hm' hv] at hi
  haveI := Measure.isProbabilityMeasure_map (μ := iid p)
    (report_measurable hm' hv).aemeasurable
  haveI := probability p hm' hv
  have hf' : Measurable (fun x ↦ f (forget (T := T) x)) := hf.comp measurable_forget
  have h := KLTest.upper hb hi _ hf' K fun _ ↦ hk _
  have he : (∫ x, f (forget x) ∂(iid p).map (report (augment m t) v)) =
      ∫ x, f x ∂(iid p).map (report m v) := by
    rw [integral_map (report_measurable hm' hv).aemeasurable hf'.aestronglyMeasurable,
      integral_map (report_measurable hm hv).aemeasurable hf.aestronglyMeasurable]
    rfl
  rw [he] at h
  have hu := exp_bound p hm ht hs hc hv hf hk
  linarith only [h,hu]

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskRate -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

variable [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace T] [Nonempty T]
    {G : Type*} [MeasurableSpace G] [Monoid G] {L : A → G} {b : ℝ}

omit [Nonempty A] [StandardBorelSpace A] [StandardBorelSpace M] [Nonempty M]
  [StandardBorelSpace T] [Nonempty T] in
lemma keep (hv : Late p L m v) (t : A → T) : Late p L (augment m t) v := by
  refine ⟨hv.1,fun n ↦ ?_⟩
  obtain ⟨F,hF,h⟩ := hv.2 n
  let d := fun u : (ℕ → M × T) × (ℕ → G) ↦ (Prod.fst ∘ u.1,u.2)
  have hd : Measurable d := (measurable_pi_lambda _ fun i ↦
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd
  exact ⟨_,hF.comp hd,h⟩

/-- Removing increasingly predictable marks. It is enough to find one
refinement at each accuracy. The exceptional sets need not be nested.
The information carried by a refinement on its exceptional set is unrestricted. -/
theorem unmask
    (hm : Measurable m) (hb : 0 ≤ b)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (t : A → T) (s : Set A),
      Measurable t ∧ MeasurableSet s ∧ SimpleOff m t s ∧ p.real s ≤ δ ∧
      rate p L (augment m t) ≤ ENNReal.ofReal (b + δ)) :
    rate p L m ≤ ENNReal.ofReal b := by
  refine iSup_le fun v ↦ iSup_le fun hv ↦ ?_
  rw [cost p hm hv.1]
  haveI := Measure.isProbabilityMeasure_map (μ := iid p)
    (report_measurable hm hv.1).aemeasurable
  haveI := probability p hm hv.1
  refine KLTest.Bounds.div_le ?_
  intro f hf K hK
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := ε / (1 + 2 * exp K)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,s,ht,hs,hc,hp,hr⟩ := h δ hδ
  have hi := (rate_ge (measurable_augment hm ht) (keep hv t)).trans hr
  have hu := probe_bound hm ht hs hc hv.1 hf hK (add_nonneg hb hδ.le) hi
  have he : δ * (1 + 2 * exp K) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hu,he,mul_le_mul_of_nonneg_left hp (exp_pos K).le]

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskWalk -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

variable [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace T] [Nonempty T]
    {G : Type*} [MeasurableSpace G] [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G] [IsLeftCancelMul G] {L : A → G} {b : ℝ}

/-- Each tolerance requires just one finite walk, with no lower bound
on its length. On the exceptional set the extra signal can carry the
entire letter, even if that letter has infinite entropy. -/
def WalkBounds (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (T : Type*) [MeasurableSpace T] (b : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ (t : A → T) (s : Set A) (n : ℕ),
    Measurable t ∧ MeasurableSet s ∧ SimpleOff m t s ∧ p.real s ≤ δ ∧ 0 < n ∧
      walk_entropy p L (augment m t) n ≤ n • ENNReal.ofReal (b+δ)

theorem masked_upper (hL : Measurable L) (hm : Measurable m) (hb : 0 ≤ b)
    (H : WalkBounds p L m T b) : rate p L m ≤ ENNReal.ofReal b := by
  refine unmask (T := T) hm hb fun δ hδ ↦ ?_
  obtain ⟨t,s,n,ht,hs,hc,hp,hn,he⟩ := H δ hδ
  exact ⟨t,s,ht,hs,hc,hp,le_by_walk hL (measurable_augment hm ht) hn he⟩

/-- A lower estimate on the information of a visible tail record
and compatible upper estimates on masked exact products suffice.
Finiteness of the visible information follows. -/
theorem pin [StandardBorelSpace Y] [Nonempty Y]
    (hL : Measurable L) (hm : Measurable m) (hb : 0 ≤ b)
    (H : WalkBounds p L m T b) (hv : Late p L m v)
    (hi : ENNReal.ofReal b ≤ excess (iid p) (marks m) first v) :
    rate p L m = ENNReal.ofReal b ∧ excess (iid p) (marks m) first v = ENNReal.ofReal b ∧
      residual p L m v = 0 := by
  have hu := masked_upper hL hm hb H
  have ha := rate_ge hm hv
  exact ⟨hu.antisymm (hi.trans ha),(ha.trans hu).antisymm hi,
    no_deficit hm hv (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ha.trans hu)) (hu.trans hi)⟩

theorem masked_events [StandardBorelSpace Y] [Nonempty Y]
    (hL : Measurable L) (hm : Measurable m) (hb : 0 ≤ b)
    (H : WalkBounds p L m T b) (hv : Late p L m v)
    (D : Record (iid p) (visible m v) (tailSeq 1) first)
    (hi : ENNReal.ofReal b ≤ excess (iid p) (marks m) first v)
    (E : Set (ℕ → A)) : tail_event p L m E ↔ seen p (visible m v) E :=
  all_events hL hm hv D (pin hL hm hb H hv hi).2.2 E

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskWitness -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address PairCost

namespace Mask

variable {A M T : Type*} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace T]
    [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {m : A → M} {t : A → T}

variable {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y}

variable [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace T] [Nonempty T]
    {G : Type*} [MeasurableSpace G] [Monoid G] [StandardBorelSpace G] [MeasurableMul₂ G] [IsLeftCancelMul G] {L : A → G} {b : ℝ}

/-- A single bounded probe on an arbitrary readable output. -/
def value (p : Measure A) [IsProbabilityMeasure p] (m : A → M) (v : (ℕ → A) → Y)
    (f : ((ℕ → M) × Y) × A → ℝ) : ℝ :=
  (∫ x, f x ∂(iid p).map (report m v)) + 1 - ∫ x, exp (f x) ∂reference p m v

omit [StandardBorelSpace G] [MeasurableMul₂ G] [IsLeftCancelMul G] [Nonempty M] in
lemma witness (hm : Measurable m) (h : ENNReal.ofReal b < rate p L m) :
    ∃ (v : (ℕ → A) → ℝ) (f : ((ℕ → M) × ℝ) × A → ℝ) (K : ℝ),
      Late p L m v ∧ Measurable f ∧ (∀ x, |f x| ≤ K) ∧ b < value p m v f := by
  by_contra hn
  apply not_le_of_gt h
  refine iSup_le fun v ↦ iSup_le fun hv ↦ ?_
  rw [cost p hm hv.1]
  haveI := Measure.isProbabilityMeasure_map (μ := iid p)
    (report_measurable hm hv.1).aemeasurable
  haveI := probability p hm hv.1
  refine KLTest.Bounds.div_le ?_
  intro f hf K hk
  exact sub_le_iff_le_add.mp (le_of_not_gt
    (fun hl ↦ hn ⟨v,f,K,hv,hf,hk,hl⟩))

omit [StandardBorelSpace G] [MeasurableMul₂ G] [IsLeftCancelMul G] in
lemma protect [StandardBorelSpace Y] [Nonempty Y] (hm : Measurable m)
    (ht : Measurable t) {s : Set A} (hs : MeasurableSet s) (hc : SimpleOff m t s)
    (hv : Late p L m v) {f : ((ℕ → M) × Y) × A → ℝ} (hf : Measurable f)
    {K : ℝ} (hk : ∀ x, |f x| ≤ K) :
    ENNReal.ofReal (value p m v f - 2 * exp K * p.real s) ≤ rate p L (augment m t) := by
  by_cases h : rate p L (augment m t) = ∞
  · simp [h]
  rw [ENNReal.ofReal_le_iff_le_toReal h]
  have hi := rate_ge (measurable_augment hm ht) (keep hv t)
  have hu := probe_bound hm ht hs hc hv.1 hf hk ENNReal.toReal_nonneg
    (hi.trans (ENNReal.ofReal_toReal h).symm.le)
  unfold value
  linarith only [hu]


/-- Every strict lower bound on tail information has one finite price
per unit of masked probability, uniformly over all finite walks. -/
theorem obstruction (hL : Measurable L) (hm : Measurable m)
    (h : ENNReal.ofReal b < rate p L m) :
    ∃ (b' D : ℝ), b < b' ∧ 0 < D ∧
      ∀ (t : A → T) (s : Set A), Measurable t → MeasurableSet s → SimpleOff m t s →
        ∀ n : ℕ, n • ENNReal.ofReal (b' - D * p.real s) ≤
          walk_entropy p L (augment m t) n := by
  obtain ⟨v,f,K,hv,hf,hk,hb⟩ := witness hm h
  refine ⟨_,2 * exp K,hb,by positivity,fun t s ht hs hc n ↦ ?_⟩
  have hu := protect hm ht hs hc hv hf hk
  exact (nsmul_le_nsmul_right hu n).trans (walk_lower hL (measurable_augment hm ht) p n)

end Mask

end FlagRecovery.PositionTail
end

/-! ### MaskBoundary -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open FlagRecovery.Barrier.Address

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    {g : (ℕ → A) → Z}

open PairCost

variable {G M : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [StandardBorelSpace G] [MeasurableInv G]
    [MulAction G Y] [MeasurableSMul₂ G Y] [TopologicalSpace Y] [PolishSpace Y]
    [BorelSpace Y] [Nonempty Y] [MeasurableSpace M]
    [StandardBorelSpace M] [Nonempty M] [StandardBorelSpace A] [Nonempty A]
    {L : A → G} {m : A → M}


open Mask

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] {b : ℝ}

/-- A position estimator may use all marks at every step and need only
converge along a single subsequence. The comparison is with exact
products and their literal conditional entropies. -/
theorem masked_boundary
    (hL : Measurable L) (hm : Measurable m) (hb : 0 ≤ b)
    (H : WalkBounds p L m T b) (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    {n : ℕ → ℕ} (hn : ∀ i, i ≤ n i) {F : ℕ → (ℕ → M) × G → Y}
    (hF : ∀ i, Measurable (F i))
    (h : ∀ᵐ w ∂iid p, Tendsto (fun i ↦ F i (marks m w,position L (takeWord (n i) w)))
      atTop (𝓝 (v w)))
    (hi : ENNReal.ofReal b ≤ excess (iid p) (marks m) first v) :
    rate p L m = ENNReal.ofReal b ∧ excess (iid p) (marks m) first v = ENNReal.ofReal b ∧
    ∀ E : Set (ℕ → A), tail_event p L m E ↔ seen p (visible m v) E := by
  have hl := of_position_limit hv hn hF h
  obtain ⟨h₁,h₂,h₃⟩ := pin hL hm hb H hl hi
  exact ⟨h₁,h₂,all_events hL hm hl (action_record hL hm hv he) h₃⟩

end FlagRecovery.PositionTail
end
