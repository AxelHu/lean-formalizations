import Likelihood.Averages
import Directions.Coupling

/-! # One-step density and restoration of the independent letter -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section ChangeLaw

section Reverse
variable {Z : Type*} [MeasurableSpace Z] {P Q : Measure Z}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Only the part of the product law absolutely continuous with respect to the
joint law survives tilting. The inequality has the useful orientation. -/
theorem remove (ha : P ≪ Q) {H : Z → ℝ≥0∞} (hh : Measurable H) :
    ∫⁻ z, ENNReal.ofReal (exp (-llr P Q z)) * H z ∂P ≤ ∫⁻ z, H z ∂Q := by
  apply le_trans _ (lintegral_mono' (Measure.withDensity_rnDeriv_le Q P) (le_refl H))
  rw [lintegral_withDensity_eq_lintegral_mul P (Measure.measurable_rnDeriv Q P) hh]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [exp_neg_llr ha,Measure.rnDeriv_lt_top Q P] with x hx hf
  change exp (-llr P Q x) = (Q.rnDeriv P x).toReal at hx
  rw [hx,ENNReal.ofReal_toReal hf.ne]
  rfl

end Reverse
open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}

def read (v : (ℕ → A) → Y) (w : ℕ → A) := (w 0,v w)

def one (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) :=
  llr ((iid p).map (read v)) (p.prod ((iid p).map v))

def logStep (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) :=
  one p v ∘ read v

lemma read_m (hv : Measurable v) : Measurable (read v) :=
  (measurable_pi_apply _).prodMk hv

lemma one_m (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) :
    Measurable (one p v) := measurable_llr ..

lemma head_law (p : Measure A) [IsProbabilityMeasure p] : (iid p).map first = p := by
  conv_lhs => rw [← iid_prepend p,Measure.map_map measurable_first measurable_prepend]
  change (p.prod (iid p)).map Prod.fst = _
  rw [Measure.map_fst_prod,measure_univ,one_smul]

variable [StandardBorelSpace Y] [Nonempty Y]
    {M : Type*} [MeasurableSpace M] [Subsingleton M] [Nonempty M] {m : A → M}

theorem cost (hv : Measurable v) (hm : Measurable m)
    (hi : excess (iid p) (marks m) first v = ENNReal.ofReal s) (hs : 0 ≤ s) :
    (iid p).map (read v) ≪ p.prod ((iid p).map v) ∧ Integrable (logStep p v) (iid p) ∧
    (∫ x, logStep p v x ∂iid p) = s := by
  have h := (bare_joint (measurable_marks hm) measurable_first hv (r := iid p)).trans hi
  rw [head_law] at h
  change klDiv ((iid p).map (read v)) _ = _ at h
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (read_m hv).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  obtain ⟨ha,he⟩ := klDiv_ne_top_iff.mp (h.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨ha,he.comp_measurable (read_m hv),?_⟩
  have hh := congrArg ENNReal.toReal h
  rw [toReal_klDiv_of_measure_eq ha (by simp),ENNReal.toReal_ofReal hs,
    integral_map (read_m hv).aemeasurable he.aestronglyMeasurable] at hh
  exact hh

end ChangeLaw

section OneStep

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

def appendLetter (w : (Fin n → A)) (a : A) : Fin (n+1) → A :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ A) 0).symm (a,w)

lemma append_m (n : ℕ) :
    Measurable (fun t : (Fin n → A) × A ↦ appendLetter t.1 t.2) :=
  (MeasurableEquiv.measurable _).comp (measurable_snd.prodMk measurable_fst)

lemma append_eq (n : ℕ) (a : A) (w : ℕ → A) :
    appendLetter (takeWord n w) a = takeWord (n+1) (prepend a w) := by
  unfold appendLetter
  rw [← split_at_succ n a w,MeasurableEquiv.symm_apply_apply]

lemma prep_law (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving (fun t : A × (ℕ → A) ↦ prepend t.1 t.2) (p.prod (iid p)) (iid p) :=
  ⟨measurable_prepend,iid_prepend p⟩

omit [MeasurableSpace Y] in
lemma prep_point
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w))) :
    ∀ᵐ t ∂p.prod (iid p), v (prepend t.1 t.2) = U (t.1,v t.2) := by
  have h : ∀ᵐ w ∂(p.prod (iid p)).map (fun t ↦ prepend t.1 t.2),
      v w = U (w 0,v (tailSeq 1 w)) := by rwa [iid_prepend]
  exact ae_of_ae_map measurable_prepend.aemeasurable h

theorem image (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w))) :
    MeasurePreserving (fun t : A × Y ↦ (t.1,U t)) (p.prod ((iid p).map v))
      ((iid p).map (read v)) := by
  refine ⟨measurable_fst.prodMk hU,?_⟩
  have mp : MeasurePreserving (Prod.map id v) (p.prod (iid p)) (p.prod ((iid p).map v)) :=
    (MeasurePreserving.id p).prod ⟨hv,rfl⟩
  rw [← mp.map_eq,Measure.map_map (measurable_fst.prodMk hU) mp.measurable]
  conv_rhs => rw [← (prep_law p).map_eq,Measure.map_map (read_m hv) measurable_prepend]
  apply Measure.map_congr
  filter_upwards [prep_point he] with t ht
  exact Prod.ext rfl ht.symm

def discount (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) (z : A × Y) :=
  ENNReal.ofReal (exp (-one p v z))

lemma discount_m (p : Measure A) [IsProbabilityMeasure p] (v : (ℕ → A) → Y) :
    Measurable (discount p v) := (one_m p v).neg.exp.ennreal_ofReal

theorem step (hv : Measurable v) (hU : Measurable U)
    (he : ∀ᵐ w ∂iid p, v w = U (w 0,v (tailSeq 1 w)))
    (ha : (iid p).map (read v) ≪ p.prod ((iid p).map v))
    {H : A × Y → ℝ≥0∞} (hh : Measurable H) :
    ∫⁻ t : A × Y, discount p v (t.1,U t) * H (t.1,U t) ∂p.prod ((iid p).map v) ≤
      ∫⁻ t, H t ∂p.prod ((iid p).map v) := by
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) (read_m hv).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := iid p) hv.aemeasurable
  apply le_trans _ (remove ha hh)
  exact ((image hv hU he).lintegral_comp ((discount_m p v).mul hh)).le

end OneStep

section SwapInputs

section Order
variable {A B Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y]
    {p : Measure A} {q : Measure B} {r : Measure Y}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]

lemma order {K : B × A × Y → ℝ≥0∞} (hk : Measurable K) :
    (∫⁻ a, ∫⁻ t : B × Y, K (t.1,a,t.2) ∂q.prod r ∂p) =
      ∫⁻ b, ∫⁻ t : A × Y, K (b,t) ∂p.prod r ∂q := by
  have hm : Measurable (fun z : (A × B) × Y ↦ K (z.1.2,z.1.1,z.2)) :=
    hk.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hm' : Measurable (fun z : A × B ↦ ∫⁻ y, K (z.2,z.1,y) ∂r) :=
    hm.lintegral_prod_right'
  have h := lintegral_lintegral_swap (μ := p) (ν := q)
    (f := fun a b ↦ ∫⁻ y, K (b,a,y) ∂r) hm'.aemeasurable
  refine Eq.trans (lintegral_congr fun a ↦ ?_) (h.trans (lintegral_congr fun b ↦ ?_))
  · exact lintegral_prod _ (hk.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  exact (lintegral_prod _ (hk.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm

end Order

end SwapInputs

section Refill

open FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
variable {A : Type u} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {Y : Type*} [MeasurableSpace Y] {v : (ℕ → A) → Y} {n : ℕ} {s r : ℝ}
variable {U : A × Y → Y} {m : ℕ}

theorem glued (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    MeasurePreserving (fun t : (Fin n → A) × A ↦ appendLetter t.1 t.2)
      ((wordsLaw p n).prod p) (wordsLaw p (n+1)) := by
  have mp : MeasurePreserving (Prod.map (takeWord n) id) ((iid p).prod p)
      ((wordsLaw p n).prod p) :=
    (show MeasurePreserving (takeWord n) (iid p) (wordsLaw p n) from
      ⟨measurable_takeWord n,rfl⟩).prod (MeasurePreserving.id p)
  refine ⟨append_m n,?_⟩
  rw [← mp.map_eq,Measure.map_map (append_m n) mp.measurable]
  have h := (prep_law p).comp (Measure.measurePreserving_swap (μ := iid p) (ν := p))
  conv_rhs => unfold wordsLaw; rw [← h.map_eq,Measure.map_map (measurable_takeWord _) h.measurable]
  exact Measure.map_congr (ae_of_all _ (fun t ↦ append_eq n t.2 t.1))

theorem refill (p : Measure A) [IsProbabilityMeasure p] {η : Measure Y}
    [IsProbabilityMeasure η] {H : (Fin (n+1) → A) × Y → ℝ≥0∞} (hh : Measurable H) :
    (∫⁻ w, ∫⁻ t, H (appendLetter w t.1,t.2) ∂p.prod η ∂wordsLaw p n) =
      ∫⁻ z, H z ∂(wordsLaw p (n+1)).prod η := by
  let K := fun z : (Fin n → A) × A × Y ↦ H (appendLetter z.1 z.2.1,z.2.2)
  have hm : Measurable K :=
    hh.comp (((append_m n).comp (measurable_fst.prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  rw [← lintegral_prod K hm.aemeasurable]
  rw [← (measurePreserving_prodAssoc (wordsLaw p n) p η).lintegral_comp hm]
  exact ((glued p n).prod (MeasurePreserving.id η)).lintegral_comp hh

end Refill

end Likelihood
end
