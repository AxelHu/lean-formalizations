import Coded.Charts
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Completion

/-! # Resampling a measurable boundary and reading it from every position tail -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Atlas
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Graph

variable {A Y : Type*} [MetricSpace Y] {v : (ℕ → A) → Y} {δ : ℝ}

/-- On any compact part of the graph, equality on a finite prefix
forces the values close, even when the observation is discontinuous. -/
theorem prefix_uniform [TopologicalSpace A] [T2Space A]
    {K : Set ((ℕ → A) × Y)} (hK : IsCompact K)
    (hg : K ⊆ {x | v x.1 = x.2}) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ x ∈ K, ∀ y ∈ K, (∀ i < n, x.1 i = y.1 i) → dist x.2 y.2 < δ := by
  let P := ((ℕ → A) × Y) × ((ℕ → A) × Y)
  let U (n : ℕ) : Set P :=
    {z | dist z.1.2 z.2.2 < δ} ∪ ⋃ i : ℕ, ⋃ (_ : i < n), {z | z.1.1 i ≠ z.2.1 i}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply IsOpen.union
    · exact isOpen_lt (continuous_fst.snd.dist continuous_snd.snd) continuous_const
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      isOpen_ne_fun ((continuous_apply i).comp continuous_fst.fst)
        ((continuous_apply i).comp continuous_snd.fst)
  have hm : Monotone U := by
    intro m n h z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨hi,hi'⟩ := mem_iUnion.mp hi
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨lt_of_lt_of_le hi h,hi'⟩⟩)
  have hc : K ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : x.1 = y.1
    · have h' : x.2 = y.2 := (hg hx).symm.trans ((congrArg v h).trans (hg hy))
      exact mem_iUnion.mpr ⟨0,Or.inl (show dist x.2 y.2 < δ by rwa [h',dist_self])⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact mem_iUnion.mpr ⟨i+1,Or.inr (mem_iUnion.mpr
      ⟨i,mem_iUnion.mpr ⟨Nat.lt_succ_self i,hi⟩⟩)⟩
  obtain ⟨n,hn⟩ := (hK.prod hK).elim_directed_cover U ho hc hm.directed_le
  refine ⟨n,fun x hx y hy he => ?_⟩
  rcases hn (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩) with h | h
  · exact h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨hi,hne⟩ := mem_iUnion.mp hi
  exact (hne (he i hi)).elim

variable [MeasurableSpace A] [StandardBorelSpace A]

theorem good_graph [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {α : ℝ} (μ : Measure (ℕ → A)) [IsFiniteMeasure μ] (hv : Measurable v)
    (hδ : 0 < δ) (hα : 0 < α) :
    ∃ (n : ℕ) (B : Set (ℕ → A)), MeasurableSet B ∧ μ.real B < α ∧
      ∀ x ∉ B, ∀ y ∉ B, (∀ i < n, x i = y i) → dist (v x) (v y) < δ := by
  letI := upgradeStandardBorel A
  let f (w : ℕ → A) := (w,v w)
  have hf : Measurable f := measurable_id.prodMk hv
  let T : Set ((ℕ → A) × Y) := {z | v z.1 = z.2}
  have hT : MeasurableSet T := measurableSet_eq_fun (hv.comp measurable_fst) measurable_snd
  obtain ⟨K,hg,hK,h⟩ := hT.exists_isCompact_diff_lt
    (measure_ne_top (μ.map f) T) (ENNReal.ofReal_pos.mpr hα).ne'
  obtain ⟨n,hn⟩ := prefix_uniform hK hg hδ
  have hm := hT.diff hK.measurableSet
  rw [Measure.map_apply hf hm] at h
  refine ⟨n,f ⁻¹' (T \ K),hf hm,ENNReal.toReal_lt_of_lt_ofReal h,?_⟩
  intro x hx y hy he
  exact hn (f x) (by by_contra e; exact hx ⟨rfl,e⟩)
    (f y) (by by_contra e; exact hy ⟨rfl,e⟩) he

end Graph

section Resample

variable {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {δ α : ℝ}
open UniformSpace

omit [MeasurableSpace A] [StandardBorelSpace A] in
theorem keep (n : ℕ) (z : (ℕ → A) × (ℕ → A)) :
    takeWord n (Probe.splice n z) = takeWord n z.1 := by
  funext i
  simp [takeWord,Probe.splice,Probe.joinAt,glueMarks,i.isLt]

/-- Both marginals have the original law. Agreement of the prefix
is sufficient. No modulus of continuity of the observation enters. -/
theorem resample (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v)
    (hδ : 0 < δ) (hα : 0 < α) :
    ∀ᶠ n in atTop, ((iid p).prod (iid p)).real
      {z | δ ≤ dist (v (Probe.splice n z)) (v z.1)} ≤ α := by
  letI : MeasurableSpace (Completion Y) := borel _
  letI : BorelSpace (Completion Y) := ⟨rfl⟩
  have hm : Measurable (fun w => (v w : Completion Y)) :=
    (Completion.continuous_coe Y).measurable.comp hv
  obtain ⟨N,B,hB,hb,h⟩ := good_graph (iid p) hm hδ (half_pos hα)
  filter_upwards [eventually_ge_atTop N] with n hn
  let ρ := (iid p).prod (iid p)
  have hf : MeasurePreserving Prod.fst ρ (iid p) := measurePreserving_fst
  refine le_trans (b := ρ.real (Probe.splice n ⁻¹' B ∪ Prod.fst ⁻¹' B)) ?_ ?_
  · refine measureReal_mono ?_
    intro z hz
    by_contra! h'
    rw [mem_union,not_or] at h'
    have he := h _ h'.1 _ h'.2 (fun i hi =>
      congrFun (keep n z) ⟨i,hi.trans_le hn⟩)
    rw [Completion.dist_eq] at he
    exact (not_lt.mpr hz) he
  · refine (measureReal_union_le _ _).trans ?_
    rw [hf.measureReal_preimage hB.nullMeasurableSet]
    have hp : MeasurePreserving (Probe.splice n) ρ (iid p) := Probe.splice_law p n
    rw [hp.measureReal_preimage hB.nullMeasurableSet]
    linarith

end Resample

section Mass

variable {A Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y} {δ α : ℝ}
/-- The sections of an event are expensive on B.  No measurability
of a chosen witness to this lower bound is needed. -/
theorem sections {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {μ : Measure X} {ν : Measure T} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set X} {E : Set (X × T)} (hB : MeasurableSet B) (hE : MeasurableSet E)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ x ∂μ, x ∈ B → c ≤ ν.real (Prod.mk x ⁻¹' E)) :
    c * μ.real B ≤ (μ.prod ν).real E := by
  have h' : ENNReal.ofReal c * μ B ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE,← setLIntegral_const,← lintegral_indicator hB]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with x hx
    by_cases hb : x ∈ B
    · rw [indicator_of_mem hb]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hx hb)
    rw [indicator_of_notMem hb]
    exact zero_le _
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) h'
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at ht

variable {G : Type*} [Monoid G] [MulAction G Y] {L : A → G}

/-- Equivariance identifies the independently resampled observation
with an independent boundary value acted on by the initial word. -/
theorem test_mass (p : Measure A) [IsProbabilityMeasure p] (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w))
    (hδ : 0 < δ) (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ((iid p).prod (iid p)).real
      {z | δ ≤ dist (position L (takeWord n z.1) • v z.2) (v z.1)} ≤ α := by
  filter_upwards [resample p hv hδ hα] with n hn
  refine le_trans (le_of_eq (measureReal_congr ?_)) hn
  filter_upwards [(Probe.splice_law p n).quasiMeasurePreserving.ae
    (equivariant_word he n)] with z hz
  rw [keep,Probe.after_splice] at hz
  apply propext
  change (δ ≤ dist _ _) ↔ (δ ≤ dist (v (Probe.splice n z)) (v z.1))
  rw [hz]

end Mass

section Words

theorem extend_on {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [Nonempty Y] {U : Set X} (hu : U.Countable) (f : X → Y) :
    ∃ F : X → Y, Measurable F ∧ EqOn F f U := by
  classical
  let y := Classical.arbitrary Y
  let F (x : X) := if x ∈ U then f x else y
  refine ⟨F,?_,fun x hx => if_pos hx⟩
  intro S _
  by_cases h : y ∈ S
  · apply MeasurableSet.of_compl
    apply Set.Countable.measurableSet
    apply hu.mono
    intro x hx
    by_contra hx'
    exact hx (show F x ∈ S by simpa [F,hx'] using h)
  · apply Set.Countable.measurableSet
    apply hu.mono
    intro x hx
    change F x ∈ S at hx
    by_contra hx'
    exact h (by simpa [F,hx'] using hx)

variable {A : Type*} [MeasurableSpace A] {p : Measure A} [IsProbabilityMeasure p]
    {T : Set A}

def words (T : Set A) (n : ℕ) : Set (Fin n → A) := {w | ∀ i, w i ∈ T}

omit [MeasurableSpace A] in
theorem words_countable (hT : T.Countable) (n : ℕ) : (words T n).Countable :=
  Set.countable_pi (fun _ => hT)

theorem shift_law (p : Measure A) [IsProbabilityMeasure p] (i : ℕ) :
    MeasurePreserving (tailSeq i) (iid p) (iid p) :=
  ⟨measurable_tailSeq i,tail_stationary p i⟩

theorem words_ae (ht : ∀ᵐ a ∂p, a ∈ T) (n : ℕ) :
    ∀ᵐ w ∂iid p, takeWord n w ∈ words T n := by
  have hf : MeasurePreserving first (iid p) p := ⟨measurable_first,first_law p⟩
  apply ae_all_iff.mpr
  intro i
  have h := (hf.comp (shift_law p i.val)).quasiMeasurePreserving.ae ht
  simpa [first,tailSeq,takeWord] using h

end Words

section Delayed

variable {A Y G : Type*} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace Y]
    {p : Measure A} [IsProbabilityMeasure p] {v : (ℕ → A) → Y}
    [Monoid G] [MulAction G Y] {L : A → G}

/-- A common subsequence works for almost every fixed starting value,
without contraction, moments or an independence condition on the two
coordinates of the boundary. -/
theorem anchor [MetricSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ u ∂iid p, ∀ᵐ w ∂iid p,
      Tendsto (fun i => position L (takeWord (ns i) w) • v u) atTop (𝓝 (v w)) := by
  have hc : TendstoInMeasure ((iid p).prod (iid p))
      (fun n z => position L (takeWord n z.1) • v z.2) atTop (v ∘ Prod.fst) := by
    apply tendstoInMeasure_iff_measureReal_dist.mpr
    intro ε hε
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
    · intro b hb
      filter_upwards [test_mass p hv he hε (half_pos hb)] with n hn
      exact hn.trans_lt (half_lt_self hb)
  obtain ⟨ns,hns,hs⟩ := hc.exists_seq_tendsto_ae
  have hp : MeasurePreserving Prod.swap ((iid p).prod (iid p)) ((iid p).prod (iid p)) :=
    Measure.measurePreserving_swap
  exact ⟨ns,hns,Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae hs)⟩

/-- A measurable pathwise equivariant observation is already readable
at every delayed position tail, even for a monoid action. -/
theorem delayed [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace G]
    [MeasurableSMul₂ G Y] {M : Type*} [MeasurableSpace M] (m : A → M)
    (hv : Measurable v)
    (he : ∀ᵐ w ∂iid p, v w = L (w 0) • v (tailSeq 1 w)) : Late p L m v := by
  letI := upgradeStandardBorel Y
  letI := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨ns,hns,hs⟩ := anchor hv he
  obtain ⟨u,hu⟩ := hs.exists
  exact of_position_limit hv (n := ns) (fun i => hns.id_le i)
    (F := fun _ z => z.2 • v u) (fun _ => measurable_snd.smul measurable_const) hu

end Delayed

end LocalTest.Masked.Atlas
end
