import Sensitivity.Reference

/-! # Stable lower bounds for forecasts with side information -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Sensitivity

section Soft

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
/-- Variational inequalities with an error uniform over the bounded
test class at each fixed height. -/
def Soft (μ : Measure Ω) (a : Ω → A) (z : Ω → Y) (b δ : ℝ) : Prop :=
  ∀ f : A × Y → ℝ, Measurable f → ∀ K : ℝ, (∀ u, |f u| ≤ K) →
    (∫ u, f u ∂μ.map (fun w => (a w,z w))) + 1 ≤
      b + (∫ u, exp (f u) ∂(μ.map a).prod (μ.map z)) + 2*δ*exp K

theorem soften {δ : ℝ} (hc : Measurable c) (ha : Measurable a) (hz : Measurable z)
    {c₀ : C} (hS : MeasurableSet S) (ht : ∀ w ∉ S, c w = c₀) (hδ : μ.real S ≤ δ)
    (hb : 0 ≤ b) (hd : excess μ c a z ≤ ENNReal.ofReal b) : Soft μ a z b δ := by
  intro f hf K hk
  apply (charge_test hc ha hz hS ht hb hd f hf K hk).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (exp_pos K).le) _

omit [StandardBorelSpace Y] [Nonempty Y] [IsProbabilityMeasure μ] in
theorem Soft.pull {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {g : Ω' → Ω}
    {δ : ℝ} (h : Soft μ a z b δ) (hg : MeasurePreserving g ν μ)
    (ha : Measurable a) (hz : Measurable z) :
    Soft ν (a ∘ g) (z ∘ g) b δ := by
  intro f hf K hk
  have hj : (ν.map fun w => ((a ∘ g) w,(z ∘ g) w)) =
      μ.map (fun w => (a w,z w)) := by
    rw [← hg.map_eq,Measure.map_map (ha.prodMk hz) hg.measurable]
    rfl
  rw [hj,← Measure.map_map ha hg.measurable,← Measure.map_map hz hg.measurable,hg.map_eq]
  exact h f hf K hk

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem Soft.read {B : Type*} [MeasurableSpace B] {g : A → B} {δ : ℝ}
    (h : Soft μ a z b δ) (hg : Measurable g) (ha : Measurable a) (hz : Measurable z) :
    Soft μ (g ∘ a) z b δ := by
  intro f hf K hk
  let F := Prod.map g (id : Y → Y)
  have hm : Measurable F := hg.prodMap measurable_id
  have hs := h (f ∘ F) (hf.comp hm) K (fun u => hk (F u))
  rw [Measure.map_prod_map μ μ ha hz] at hs
  rw [Measure.map_prod_map μ μ (hg.comp ha) hz]
  have hi : μ.map (fun w => ((g ∘ a) w,z w)) =
      (μ.map (fun w => (a w,z w))).map F := by
    rw [Measure.map_map hm (ha.prodMk hz)]
    rfl
  have hj : (μ.prod μ).map (Prod.map (g ∘ a) z) =
      ((μ.prod μ).map (Prod.map a z)).map F := by
    rw [Measure.map_map hm (ha.prodMap hz)]
    rfl
  rw [hi,hj,integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map hm.aemeasurable hf.exp.aestronglyMeasurable]
  exact hs

end Soft

section Limit

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace A] {y : Ω → Y} {δ : ℕ → ℝ}
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem soft_limit (ha : Measurable a) (hy : Measurable y)
    {F : ℕ → Ω → Y} (hf : ∀ n, Measurable (F n))
    (h : TendstoInMeasure μ F atTop y) (hδ : Tendsto δ atTop (𝓝 0))
    (hs : ∀ n, Soft μ a (F n) b (δ n)) :
    Probe.info μ a y ≤ ENNReal.ofReal b := by
  let e := embeddingReal A
  have he := measurableEmbedding_embeddingReal A
  obtain ⟨s,hm,ht⟩ := h.exists_seq_tendsto_ae
  have h₀ := he.measurable.comp ha
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (h₀.prodMk hy).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ.prod μ) (h₀.prodMap hy).aemeasurable
  rw [← Probe.info_embed he ha hy,Probe.info,Measure.map_prod_map μ μ h₀ hy]
  apply Probe.Upper.div_le
  intro f hfc K hk
  have h₁ := Probe.integral_converges (μ := μ) (h₀.prodMk hy)
    (fun n => h₀.prodMk (hf (s n))) (ht.mono fun _ hw => tendsto_const_nhds.prodMk_nhds hw)
    hfc hk
  have ht' := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae ht
  have h₂ := Probe.integral_converges (μ := μ.prod μ) (h₀.prodMap hy)
    (fun n => h₀.prodMap (hf (s n))) (ht'.mono fun _ hw => tendsto_const_nhds.prodMk_nhds hw)
    (f := fun u => exp (f u)) (Real.continuous_exp.comp hfc) (K := exp K) (fun u => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hk _)))
  have h₃ : Tendsto (fun n => 2*δ (s n)*exp K) atTop (𝓝 0) := by
    simpa using (((hδ.comp hm.tendsto_atTop).const_mul 2).mul_const (exp K))
  have h₄ := (h₂.const_add b).add h₃
  rw [add_zero] at h₄
  apply le_of_tendsto_of_tendsto (h₁.add_const 1) h₄
  apply Eventually.of_forall
  intro n
  have hx := (hs (s n)).read he.measurable ha (hf (s n)) f hfc.measurable K hk
  rw [Measure.map_prod_map μ μ h₀ (hf _)] at hx
  exact hx

end Limit

section Forecast

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent
variable {Ω A C Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {z : Ω → Y}
    {c : Ω → C} {S : Set Ω} {K b : ℝ}
variable [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace A] {y : Ω → Y} {δ : ℕ → ℝ}
omit [StandardBorelSpace Y] [Nonempty Y] in
theorem no_soft (ha : Measurable a) (hy : Measurable y)
    (hi : ENNReal.ofReal b < Probe.info μ a y) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : Ω → Y, Measurable z →
      μ.real {w | d ≤ dist (z w) (y w)} ≤ d → ¬ Soft μ a z b d := by
  by_contra! hh
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF he hn using fun n => hh (d n) (hd n)
  refine hi.not_ge (soft_limit ha hy hF ?_ hl hn)
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n h
  exact (measureReal_mono (fun _ hw => h.le.trans hw)).trans (he n)

end Forecast

section Uniform

open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical
open LocalTest.Masked.Descent

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {p : Measure A} [IsProbabilityMeasure p] {t : A → A}
    {n i k : ℕ}
variable {E : Set A} {x : A} {H : ℝ}
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {y : (ℕ → A) → Y} {b : ℝ}
open Probe
def here (t : A → A) (i : ℕ) (w : ℕ → A) := ((),t (first (tailSeq i w)))

omit [StandardBorelSpace A] [Nonempty A] in
theorem here_meas (ht : Measurable t) (i : ℕ) : Measurable (here t i) :=
  measurable_const.prodMk (ht.comp (measurable_first.comp (measurable_tailSeq i)))

omit [Nonempty A] in
/-- A fixed accuracy threshold at every position, still valid after
conditioning on a mask which is constant except with small probability. -/
theorem uniform_mask (hb : 0 ≤ b) (hy : Measurable y)
    (hi : ENNReal.ofReal b < Probe.info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set A, E.Finite → p.real Eᶜ ≤ δ →
      ∀ (x : A) (n : ℕ) (z : (ℕ → A) → Y), Measurable z → miss p y δ n z ≤ δ →
        ENNReal.ofReal b < excess (iid p) (here (blank E x) n) (first ∘ tailSeq n) z := by
  have hs := info_pull (measurePreserving_snd (μ := iid p) (ν := iid p)) measurable_first hy
  obtain ⟨δ,hδ,h⟩ := no_soft (measurable_first.comp measurable_snd)
    (hy.comp measurable_snd) (hi.trans_eq hs.symm)
  refine ⟨δ,hδ,?_⟩
  intro E hf ht x n z hz hm
  have ha := (measurable_first (A := A)).comp (measurable_tailSeq n)
  have hp : MeasurePreserving (first ∘ tailSeq n) (iid p) p :=
    (show MeasurePreserving first (iid p) p from
      ⟨measurable_first,first_law p⟩).comp (shift_law p n)
  have hu := ha hf.measurableSet.compl
  have hh : (iid p).real ((first ∘ tailSeq n) ⁻¹' Eᶜ) ≤ δ :=
    (hp.measureReal_preimage hf.measurableSet.compl.nullMeasurableSet).trans_le ht
  have hg := splice_law p n
  have he : (first ∘ tailSeq n) ∘ (splice (A := A) n) = first ∘ Prod.snd := by
    funext w
    simp [after_splice]
  by_contra! hcost
  have h₁ := soften (here_meas (measurable_blank hf x) n) ha hz
    (c₀ := ((),x)) hu (by
      intro w hw
      have hw' : first (tailSeq n w) ∈ E := not_not.mp hw
      simp [here,blank,hw']) hh hb hcost
  have h₂ := h₁.pull hg ha hz
  rw [he] at h₂
  apply h _ (hz.comp hg.measurable) _ h₂
  unfold miss at hm
  rw [← hg.measureReal_preimage (s := {w | δ ≤ dist (z w) (y (tailSeq n w))})
    (measurableSet_le measurable_const (hz.dist (hy.comp (measurable_tailSeq n)))).nullMeasurableSet] at hm
  simpa only [preimage_setOf_eq,Function.comp_apply,after_splice] using hm

end Uniform

end LocalTest.Masked.Sensitivity
end
