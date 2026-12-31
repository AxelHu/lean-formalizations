import Coded.Dual
import Masked.Accounts

/-! # A fixed accuracy threshold for every forecast time -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Info

namespace Probe

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {y : Ω → Y}

def info (μ : Measure Ω) (a : Ω → A) (y : Ω → Y) : ℝ≥0∞ :=
  klDiv (μ.map fun w => (a w,y w)) ((μ.map a).prod (μ.map y))

omit [IsProbabilityMeasure μ] in
theorem info_pull {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {g : Ξ → Ω}
    (hg : MeasurePreserving g ν μ) (ha : Measurable a) (hy : Measurable y) :
    info ν (a ∘ g) (y ∘ g) = info μ a y := by
  unfold info
  rw [← Measure.map_map ha hg.measurable,← Measure.map_map hy hg.measurable]
  change klDiv (Measure.map ((fun w => (a w,y w)) ∘ g) ν) _ = _
  rw [← Measure.map_map (ha.prodMk hy) hg.measurable,hg.map_eq]

theorem info_embed {B : Type*} [MeasurableSpace B] {e : A → B}
    (he : MeasurableEmbedding e) (ha : Measurable a) (hy : Measurable y) :
    info μ (e ∘ a) y = info μ a y := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (ha.prodMk hy).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ha.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hy.aemeasurable
  have h := embed_kl (he.prodMap (MeasurableEmbedding.id (α := Y)))
    (μ.map fun w => (a w,y w)) ((μ.map a).prod (μ.map y))
  rw [Measure.map_map (he.measurable.prodMap measurable_id) (ha.prodMk hy),
    ← Measure.map_prod_map _ _ he.measurable measurable_id, Measure.map_id,
    Measure.map_map he.measurable ha] at h
  exact h

variable [StandardBorelSpace Y] [Nonempty Y]
    {M : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] [Subsingleton M] {m : Ω → M}

theorem trivial_base (hm : Measurable m) (ha : Measurable a) (hy : Measurable y) :
    excess μ m a y = info μ a y := by
  have e : (posterior μ m y).comap (Prod.fst : M × A → M) measurable_fst =
      Kernel.const _ (μ.map y) := by
    ext z s
    rw [Kernel.comap_apply, Kernel.const_apply, singleton_posterior hy hm]
  rw [excess,e,Measure.compProd_const]
  obtain ⟨w,_⟩ := (ae_of_all μ fun _ => True.intro).exists
  have h := info_embed (μ := μ) (MeasurableEmbedding.id.prodMk_left (m w)) ha hy
  have he : ((fun x => (m w, id x)) ∘ a) = fun z => (m z,a z) :=
    funext fun z => Prod.ext (Subsingleton.elim _ _) rfl
  rw [he] at h
  exact h

end Probe

end Info

section Forecast

namespace Probe

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → A} {y : Ω → Y}
    [MetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace A] {b : ℝ}

theorem predict_limit (hb : 0 ≤ b) (ha : Measurable a) (hy : Measurable y)
    {F : ℕ → Ω → Y} (hF : ∀ n, Measurable (F n))
    (h : TendstoInMeasure μ F atTop y)
    (hi : ∀ n, info μ a (F n) ≤ ENNReal.ofReal b) :
    info μ a y ≤ ENNReal.ofReal b := by
  let e := embeddingReal A
  have he := measurableEmbedding_embeddingReal A
  obtain ⟨s,_,hs⟩ := h.exists_seq_tendsto_ae
  have h0 := he.measurable.comp ha
  have h1 (n) := (info_embed (μ := μ) he ha (hF (s n))).trans_le (hi (s n))
  simp only [info,Measure.map_prod_map μ μ h0 (hF _)] at h1
  rw [← info_embed he ha hy,info,Measure.map_prod_map μ μ h0 hy]
  apply closed hb (h0.prodMk hy) (fun n => h0.prodMk (hF (s n)))
    (h0.prodMap hy) (fun n => h0.prodMap (hF (s n))) _ _ h1
  · filter_upwards [hs] with w hw
    exact tendsto_const_nhds.prodMk_nhds hw
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ)).ae hs] with w hw
    exact tendsto_const_nhds.prodMk_nhds hw

/-- The threshold is uniform over *all* approximations on this space,
even when the true information is infinite. -/
theorem forecast (hb : 0 ≤ b) (ha : Measurable a) (hy : Measurable y)
    (hi : ENNReal.ofReal b < info μ a y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Ω → Y, Measurable z →
      μ.real {w | δ ≤ dist (z w) (y w)} ≤ δ → ENNReal.ofReal b < info μ a z := by
  by_contra! hh
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have hl : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF he hn using fun n => hh (d n) (hd n)
  refine hi.not_ge (predict_limit hb ha hy hF ?_ hn)
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hl
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with n h
  exact (measureReal_mono (fun _ hw => h.le.trans hw)).trans (he n)

end Probe

end Forecast

section Splice

namespace Probe

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]

def joinAt (n : ℕ) (z : (Fin n → A) × (ℕ → A)) : ℕ → A :=
  (glueMarks id n (z.1,(),z.2)).2

def splice (n : ℕ) (z : (ℕ → A) × (ℕ → A)) : ℕ → A :=
  joinAt n (takeWord n z.1,z.2)

omit [MeasurableSpace A] in
theorem after_splice (n : ℕ) (z : (ℕ → A) × (ℕ → A)) :
    tailSeq n (splice n z) = z.2 :=
  congrArg Prod.snd (later_glue id n (takeWord n z.1) ((),z.2))

theorem splice_law (p : Measure A) [IsProbabilityMeasure p] (n : ℕ) :
    MeasurePreserving (splice n) ((iid p).prod (iid p)) (iid p) := by
  have h : Measurable (joinAt (A := A) n) :=
    measurable_snd.comp ((measurable_glue measurable_id n).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  refine ⟨h.comp (((measurable_takeWord _).comp measurable_fst).prodMk measurable_snd),?_⟩
  have e : (fun w : ℕ → A => joinAt n (takeWord n w,tailSeq n w)) = id :=
    funext fun w => congrArg Prod.snd (glue_actual id n ((),w))
  have m := (Future.fixed p n).resample h
  simp only [e,Measure.map_id] at m
  exact m.symm

variable {Y : Type*} [MeasurableSpace Y] [MetricSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [StandardBorelSpace A] {y : (ℕ → A) → Y} {b : ℝ}

def miss (p : Measure A) [IsProbabilityMeasure p] (y : (ℕ → A) → Y) (δ : ℝ)
    (n : ℕ) (z : (ℕ → A) → Y) :=
  (iid p).real {w | δ ≤ dist (z w) (y (tailSeq n w))}

/-- The same accuracy threshold works at every iid position.
The predictor need not be stationary, causal or independent of the preceding word. -/
theorem uniform (hb : 0 ≤ b) (hy : Measurable y) (hi : ENNReal.ofReal b < info (iid p) first y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ z : (ℕ → A) → Y, Measurable z →
      miss p y δ n z ≤ δ → ENNReal.ofReal b < info (iid p) (first ∘ tailSeq n) z := by
  have hs := info_pull (measurePreserving_snd (μ := iid p) (ν := iid p)) measurable_first hy
  obtain ⟨δ,hδ,h⟩ := forecast hb (measurable_first.comp measurable_snd)
    (hy.comp measurable_snd) (hi.trans_eq hs.symm)
  refine ⟨δ,hδ,fun n z hz hm => ?_⟩
  have hg := splice_law p n
  rw [← info_pull hg (measurable_first.comp (measurable_tailSeq n)) hz]
  have ha : (first ∘ tailSeq n) ∘ (splice (A := A) n) = first ∘ Prod.snd := by
    funext z
    simp [after_splice]
  rw [ha]
  apply h _ (hz.comp hg.measurable)
  unfold miss at hm
  rw [← hg.measureReal_preimage (s := {w | δ ≤ dist (z w) (y (tailSeq n w))}) (measurableSet_le measurable_const
    (hz.dist (hy.comp (measurable_tailSeq n)))).nullMeasurableSet] at hm
  simpa only [preimage_setOf_eq,Function.comp_apply,after_splice] using hm

end Probe

end Splice

end LocalTest.Masked
end
