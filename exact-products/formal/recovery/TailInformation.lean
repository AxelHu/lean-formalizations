import BinaryExperiments
import LossyObservations
import LateObservations
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! ### TailRefine -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.PositionTail

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

open FlagRecovery.Decoder

open PairCost

variable {Ω A Y B Z : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → A} {c : Ω → B} {v : Ω → Y} {g : Ω → Z}
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y]
    [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace Z] [Nonempty Z]

lemma post_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (hg : Measurable g) {f : B × Y → Z} (hf : Measurable f)
    (he : ∀ᵐ w ∂μ, f (c w,v w) = g w) :
    excess μ c a g ≤ excess μ c a v := by
  let q := fun z : B × Y ↦ (z.1,f z)
  have hq : Measurable q := measurable_fst.prodMk hf
  have ht : ∀ᵐ w ∂μ, q (c w,v w) = (c w,g w) :=
    he.mono fun _ e ↦ Prod.ext rfl e
  rw [← relative_excess hc ha hg, ← relative_excess hc ha hv]
  exact drop_given (hc.prodMk hv) ha hq ht ((posterior μ c a).comap Prod.fst measurable_fst)

omit [Nonempty Y] [Nonempty B] [Nonempty Z] [StandardBorelSpace B] in
lemma refine_cost (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {b : Y → B} (hb : Measurable b) :
    relative μ (fun w ↦ (v w,g w)) a (hb.comp measurable_fst) =
      refinedGiven μ v g a ((posterior μ (b ∘ v) a).comap b hb) := by
  have hm : MeasurableEmbedding (flipLast (Y := Y) (X := Z) (Z := A)) :=
    measurable_flipLast.measurableEmbedding (Function.LeftInverse.injective
      (show Function.LeftInverse flipLast flipLast from fun _ ↦ rfl))
  unfold relative given refinedGiven
  rw [← embed_kl hm, Measure.map_map hm.measurable ((hv.prodMk hg).prodMk ha)]
  rfl

lemma chain_cost (hc : Measurable c) (ha : Measurable a) (hv : Measurable v)
    (hg : Measurable g) :
    excess μ c a (fun w ↦ (v w,g w)) =
      excess μ c a v + excess μ (fun w ↦ (c w,v w)) a g := by
  let U := fun w ↦ (c w,v w)
  let W := fun w ↦ (U w,g w)
  have hu : Measurable U := hc.prodMk hv
  have hw : Measurable W := hu.prodMk hg
  have e : relative μ W a (measurable_fst.comp measurable_fst) =
      relative μ (fun w ↦ (c w,v w,g w)) a measurable_fst := by
    let R := MeasurableEquiv.prodAssoc (α := B) (β := Y) (γ := Z)
    apply le_antisymm
    · exact drop_given ((hc.prodMk (hv.prodMk hg))) ha R.symm.measurable
        (ae_of_all _ fun _ ↦ rfl) _
    · exact drop_given hw ha R.measurable (ae_of_all _ fun _ ↦ rfl) _
  rw [← relative_excess hc ha (hv.prodMk hg),← e,refine_cost hu ha hg measurable_fst,
    excess_gap hg,← relative_excess hc ha hv]
  rfl

end FlagRecovery.PositionTail
end

/-! ### TailRate -/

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

variable {G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    [Monoid G] {L : A → G} {m : A → M}

open PairCost

/-- All marks are visible from the outset. -/
def marks (m : A → M) (w : ℕ → A) := m ∘ w
def first (w : ℕ → A) := w 0

@[fun_prop] lemma measurable_marks (hm : Measurable m) : Measurable (marks m) :=
  measurable_pi_lambda _ fun i ↦ hm.comp (measurable_pi_apply i)

@[fun_prop] lemma measurable_first : Measurable (first (A := A)) := measurable_pi_apply _

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]

/-- Conditional information of the *actual* marked position tail.
A real code suffices for any standard Borel valued observation. -/
def rate (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M) :=
  ⨆ f : (ℕ → A) → ℝ, ⨆ _ : Late p L m f, excess (iid p) (marks m) first f

variable [StandardBorelSpace Z] [Nonempty Z]

theorem rate_ge (hm : Measurable m) (hg : Late p L m g) :
    excess (iid p) (marks m) first g ≤ rate p L m := by
  obtain ⟨d,hd,he⟩ := (measurableEmbedding_embeddingReal Z).exists_measurable_extend
    measurable_id (fun _ ↦ inferInstance)
  have hf := hg.post (measurable_embeddingReal Z)
  unfold rate
  refine le_iSup_of_le (embeddingReal Z ∘ g) (le_iSup_of_le hf ?_)
  exact post_cost (measurable_marks hm) measurable_first hf.1 hg.1 (hd.comp measurable_snd)
    (ae_of_all _ fun w ↦ congrFun he (g w))

end FlagRecovery.PositionTail
end

/-! ### TailGap -/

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

variable {G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    [Monoid G] {L : A → G} {m : A → M}

open PairCost
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace Y] [Nonempty Y]

def visible (m : A → M) (v : (ℕ → A) → Y) (w : ℕ → A) := (marks m w,v w)

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace Y] [Nonempty Y] in
lemma visible_measurable (hm : Measurable m) (hv : Measurable v) :
    Measurable (visible m v) :=
  (measurable_marks hm).prodMk hv

/-- The one-letter information of the position tail that remains
after observing Y. This is defined without subtracting infinities. -/
def residual (p : Measure A) [IsProbabilityMeasure p] (L : A → G) (m : A → M)
    (v : (ℕ → A) → Y) :=
  ⨆ f : {f : (ℕ → A) → ℝ // Late p L m f}, excess (iid p) (visible m v) first f.val

theorem residual_ge [StandardBorelSpace Z] [Nonempty Z]
    (hm : Measurable m) (hv : Measurable v) (hg : Late p L m g) :
    excess (iid p) (visible m v) first g ≤ residual p L m v := by
  obtain ⟨d,hd,he⟩ := (measurableEmbedding_embeddingReal Z).exists_measurable_extend
    measurable_id (fun _ ↦ inferInstance)
  have hf := hg.post (measurable_embeddingReal Z)
  unfold residual
  refine le_iSup_of_le ⟨embeddingReal Z ∘ g,hf⟩ ?_
  exact post_cost (visible_measurable hm hv) measurable_first hf.1 hg.1 (hd.comp measurable_snd)
    (ae_of_all _ fun w ↦ congrFun he (g w))

theorem rate_chain (hm : Measurable m) (hv : Late p L m v) :
    rate p L m = excess (iid p) (marks m) first v + residual p L m v := by
  have ha := measurable_first (A := A)
  have hc := measurable_marks hm
  haveI : Nonempty {f : (ℕ → A) → ℝ // Late p L m f} :=
    ⟨⟨_,hv.post (measurable_embeddingReal Y)⟩⟩
  apply le_antisymm
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    have h := post_cost (μ := iid p) hc ha (hv.1.prodMk hf.1) hf.1
      measurable_snd.snd (ae_of_all _ fun _ ↦ rfl)
    rw [chain_cost hc ha hv.1 hf.1] at h
    exact h.trans (add_le_add le_rfl (residual_ge hm hv.1 hf))
  unfold residual
  rw [ENNReal.add_iSup]
  apply iSup_le
  rintro ⟨f,hf⟩
  have h := rate_ge hm (hv.pair hf)
  rw [chain_cost hc ha hv.1 hf.1] at h
  exact h

end FlagRecovery.PositionTail
end

/-! ### TailZero -/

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

variable {G M : Type*} [MeasurableSpace G] [MeasurableSpace M]
    [Monoid G] {L : A → G} {m : A → M}

open PairCost
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace M] [Nonempty M]
    [StandardBorelSpace Y] [Nonempty Y]

variable [MeasurableMul₂ G]

theorem read_late [StandardBorelSpace Z] [Nonempty Z]
    (hm : Measurable m) (hv : Measurable v)
    (D : Record (iid p) (visible m v) (tailSeq 1) first)
    (h : residual p L m v = 0) (hg : Late p L m g) :
    ∃ d : ((ℕ → M) × Y) → Z, Measurable d ∧
      ∀ᵐ w ∂iid p, d (visible m v w) = g w := by
  refine tail_test D (m := m) (L := L) ?_ hg
  intro f hf
  have he := le_antisymm ((residual_ge hm hv hf).trans h.le) bot_le
  exact klDiv_eq_zero_iff.mp he

theorem residual_iff (hm : Measurable m) (hv : Measurable v)
    (D : Record (iid p) (visible m v) (tailSeq 1) first) :
    residual p L m v = 0 ↔
      ∀ f : (ℕ → A) → ℝ, Late p L m f →
        ∃ d : ((ℕ → M) × Y) → ℝ, Measurable d ∧
          ∀ᵐ w ∂iid p, d (visible m v w) = f w := by
  refine ⟨fun h _ hf ↦ read_late hm hv D h hf,?_⟩
  intro h
  refine le_antisymm (iSup_le ?_) bot_le
  rintro ⟨f,hf⟩
  obtain ⟨d,hd,he⟩ := h _ hf
  have hs := sufficient_of_reading D.observable D.letter hf.1 hd he
  exact (klDiv_eq_zero_iff.mpr hs).le

omit [MeasurableMul₂ G] in
lemma no_deficit (hm : Measurable m) (hv : Late p L m v)
    (hi : excess (iid p) (marks m) first v ≠ ∞)
    (hr : rate p L m ≤ excess (iid p) (marks m) first v) :
    residual p L m v = 0 := by
  rw [rate_chain hm hv] at hr
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_add_le_add_left hi
  exact hr.trans (add_zero _).symm.le

/-- The whole marked position tail is visible at equality of finite rates.
The tail may be defined by a different version of the test at every time.
There is no separation, group, recurrence or finite alphabet condition. -/
theorem identify [StandardBorelSpace Z] [Nonempty Z]
    (hm : Measurable m) (hv : Late p L m v)
    (D : Record (iid p) (visible m v) (tailSeq 1) first)
    (hi : excess (iid p) (marks m) first v ≠ ∞)
    (hr : rate p L m ≤ excess (iid p) (marks m) first v)
    (hg : Late p L m g) :
    ∃ d : ((ℕ → M) × Y) → Z, Measurable d ∧
      ∀ᵐ w ∂iid p, d (visible m v w) = g w :=
  read_late hm hv.1 D (no_deficit hm hv hi hr) hg

end FlagRecovery.PositionTail
end
