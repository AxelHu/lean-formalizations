import Displacement.Scale

/-! # Outer probabilities, independence and angular labels -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Displacement
open Paired Pullback Alignment Tempo Band
universe u

section Most

variable {W V Z U : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSpace U] {p : Measure W} {q : Measure V} {r : Measure Z} {σ : Measure U}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    [IsProbabilityMeasure σ] {a b c t : ℝ} {P Q : W → Prop}

/-- No measurability of the exceptional set is required. In applying Fubini
to a test one must check measurability of the original test. -/
def Most (p : Measure W) (a : ℝ) (P : W → Prop) := p.real {w | ¬P w} ≤ a

lemma Most.imp (h : Most p a P) (he : ∀ w, P w → Q w) : Most p a Q :=
  (measureReal_mono (show {w | ¬Q w} ⊆ {w | ¬P w} from fun w hw hp ↦ hw (he w hp))).trans h

omit [IsProbabilityMeasure p] in
lemma Most.relax (h : Most p a P) (he : a ≤ b) : Most p b P := le_trans h he

lemma Most.and (h : Most p a P) (g : Most p b Q) :
    Most p (a+b) (fun w ↦ P w ∧ Q w) := by
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add h g))
  refine measureReal_mono (fun w hw ↦ ?_)
  by_cases hp : P w
  · exact Or.inr (fun hq ↦ hw ⟨hp,hq⟩)
  exact Or.inl hp

omit [IsProbabilityMeasure p] in
lemma Most.preimage {f : V → W} (h : Most p a P) (hf : MeasurePreserving f q p) :
    Most q a (fun v ↦ P (f v)) := by
  let E := {w | ¬P w}
  have hm := measurableSet_toMeasurable p E
  have he : p.real (toMeasurable p E) = p.real E := by rw [Measure.real,measure_toMeasurable];rfl
  exact (measureReal_mono (show f ⁻¹' E ⊆ f ⁻¹' toMeasurable p E from
    preimage_mono (subset_toMeasurable p E))).trans
    ((hf.measureReal_preimage hm.nullMeasurableSet).trans_le (he.trans_le h))

lemma Most.split {R : W × V → Prop} (h : Most (p.prod q) a R)
    (hc : 0 < c) (hb : a ≤ c*b) :
    Most p b (fun w ↦ Most q c (fun v ↦ R (w,v))) := by
  apply le_of_mul_le_mul_left _ hc
  apply le_trans _ ((thin {u | ¬R u} hc).trans (le_trans h hb))
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (fun w hw ↦ lt_of_not_ge hw)) hc.le

lemma Most.measured {R : W × V → Prop} (hm : MeasurableSet {u | ¬R u}) (ha : 0 ≤ a)
    (h : ∀ w, Most q a (fun v ↦ R (w,v))) : Most (p.prod q) a R := by
  rw [Most,Measure.real,Measure.prod_apply hm]
  apply (ENNReal.toReal_mono (b := ENNReal.ofReal a) ENNReal.ofReal_ne_top ?_).trans_eq
    (ENNReal.toReal_ofReal ha)
  apply le_trans (b := ∫⁻ _ : W, ENNReal.ofReal a ∂p)
  · apply lintegral_mono
    intro w
    simpa [Measure.real] using ENNReal.ofReal_le_ofReal (show q.real {v | ¬R (w,v)} ≤ a from h w)
  simp

end Most

section Reorder

variable {W V Z U : Type*} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSpace U] {p : Measure W} {q : Measure V} {r : Measure Z} {σ : Measure U}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    [IsProbabilityMeasure σ] {a b c t : ℝ} {P Q : W → Prop}

def middle (V Z U : Type*) [MeasurableSpace V] [MeasurableSpace Z] [MeasurableSpace U] :
    (Z × U) × V ≃ᵐ (V × Z) × U :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm

lemma middle_law (q : Measure V) (r : Measure Z) (σ : Measure U)
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] [IsProbabilityMeasure σ] :
    MeasurePreserving (middle V Z U) ((r.prod σ).prod q) ((q.prod r).prod σ) :=
  ((measurePreserving_prodAssoc q r σ).symm _).comp Measure.measurePreserving_swap

def expose (W V Z U : Type*) [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Z]
    [MeasurableSpace U] : W × ((Z × U) × V) ≃ᵐ (W × (V × Z)) × U :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (middle V Z U)).trans
    MeasurableEquiv.prodAssoc.symm

lemma expose_law (p : Measure W) (q : Measure V) (r : Measure Z) (σ : Measure U)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    [IsProbabilityMeasure σ] :
    MeasurePreserving (expose W V Z U) (p.prod ((r.prod σ).prod q))
      ((p.prod (q.prod r)).prod σ) :=
  ((measurePreserving_prodAssoc p (q.prod r) σ).symm _).comp
    ((MeasurePreserving.id p).prod (middle_law q r σ))

lemma fresh_law (p : Measure W) (q : Measure V) (r : Measure Z) (σ : Measure U)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
    [IsProbabilityMeasure σ] :
    MeasurePreserving (fun v : (W × (V × Z)) × U ↦ (v.1.2.2,v.2))
      ((p.prod (q.prod r)).prod σ) (r.prod σ) := by
  have hs : MeasurePreserving Prod.snd (p.prod (q.prod r)) (q.prod r) :=
    measurePreserving_snd
  have hv : MeasurePreserving Prod.snd (q.prod r) r := measurePreserving_snd
  exact (hv.comp hs).prod (MeasurePreserving.id σ)

end Reorder

section Allowance

variable {t : ℝ}

structure Allow (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1/8

namespace Allow
variable (ht : Allow t)
include ht

omit ht in
lemma cut : t^6 ≤ t^3*t^3 := by rw [← pow_add]

lemma cube : t^6 ≤ t^3 := pow_le_pow_of_le_one ht.pos.le (by linarith [ht.small]) (by decide)

lemma third : t^3 ≤ t/8 := by
  have h := pow_le_pow_left₀ ht.pos.le ht.small 2
  have := mul_le_mul_of_nonneg_left (show t^2 ≤ 1/8 by linarith) ht.pos.le
  linarith only [this]

lemma near_cost : t^6 + t^6 ≤ t := by linarith [ht.cube,ht.third,ht.pos]

lemma head_cost : t^6 + t^3 ≤ t := by linarith [ht.cube,ht.third,ht.pos]

lemma inner_cost : t^3 + t^6 + t^6 + t^6 ≤ t * (t/2) := by
  have he := mul_le_mul_of_nonneg_left ht.small (sq_nonneg t)
  linarith [ht.cube]

lemma outer_cost : t/2 + t^6 ≤ t := by linarith [ht.cube,ht.third,ht.pos]

end Allow

end Allowance

section Tag

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {z n : Ω → E}
    {W : Type u} [MeasurableSpace W] {p : Measure W} [IsProbabilityMeasure p]
    {m : Paired.Action p μ z n}
    {V : Type u} [MeasurableSpace V] {q : Measure V} [IsProbabilityMeasure q]
    {l : Paired.Action q μ z n}
    {F : Paired.Field E} {e y : E} {w : W} {v : V}
    {X Y B J N Δ Q : ℝ}
    {Z : Type u} [MeasurableSpace Z] {r : Measure Z} [IsProbabilityMeasure r]
    {o : Paired.Action r μ z n} {x : Ω} {a : Z} {t θ c d h : ℝ}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (Endo E)] [BorelSpace (Endo E)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure r] [IsProbabilityMeasure q] in
lemma tag_meas (hl : Measurable l.B) (ho : Measurable o.B) (f : Z → E)
    (hf : Measurable f) (e : E) :
    Measurable (fun u : V × Z ↦ nearLine (ray o u.2 (l.B u.1 e)) (f u.2)) := by
  letI := FiniteDimensional.proper ℝ E
  have hv : Measurable fun v ↦ l.B v e :=
    (image_meas hl).comp (show Measurable (fun v : V ↦ (v,e))
      from measurable_id.prodMk measurable_const)
  have hr : Measurable (fun u : V × Z ↦ ray o u.2 (l.B u.1 e)) :=
    (rays_meas ho).comp (measurable_snd.prodMk (hv.comp measurable_fst))
  exact ((hr.sub (hf.comp measurable_snd)).norm).min ((hr.add (hf.comp measurable_snd)).norm)

lemma tag_joint (hl : Measurable l.B) (ho : Measurable o.B)
    {f : Z → E} (hf : Measurable f) (he : e ≠ 0) (hc : 0 ≤ c)
    (hh : ∀ y : E, y ≠ 0 → r.real {a | h < nearLine (ray o a y) (f a)} ≤ c) :
    Most (q.prod r) c (fun u ↦ nearLine (ray (l.join o) u e) (f u.2) ≤ h) := by
  change Most (q.prod r) c (fun u ↦ nearLine (ray o u.2 (l.B u.1 e)) (f u.2) ≤ h)
  refine Most.measured ?_ hc (fun v ↦ ?_)
  · simp only [not_le]
    exact measurableSet_lt measurable_const (tag_meas hl ho f hf e)
  simp only [Most,not_le]
  exact hh (l.B v e) (image_ne l v he)

end Tag

end Displacement
end
