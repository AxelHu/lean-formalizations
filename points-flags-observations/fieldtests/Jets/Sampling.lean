import Jets.Obstruction

/-! # The iid zero-set criterion -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Jets
open LocalTest.Masked.Atlas

section Resample

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

/-- An arbitrary Borel event, resampled after longer and longer
prefixes. The subsequence is deterministic and the new tail is
the same independent sample along the whole subsequence. -/
theorem resampling (p : Measure A) [IsProbabilityMeasure p]
    {E : Set (ℕ → A)} (he : MeasurableSet E) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a ∂iid p, a ∈ E →
      ∀ᵐ b ∂iid p, ∀ᶠ i : ℕ in atTop, Probe.splice (k i) (a,b) ∈ E := by
  let f := E.indicator (fun _ ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator he
  have ht : TendstoInMeasure ((iid p).prod (iid p)) (fun n ↦ f ∘ Probe.splice n)
      atTop (f ∘ Prod.fst) := by
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    apply tendsto_order.mpr
    constructor
    · intro r hr
      exact Eventually.of_forall fun _ ↦ hr.trans_le measureReal_nonneg
    intro r hr
    filter_upwards [Atlas.resample p hf hε (half_pos hr)] with n hn
    exact hn.trans_lt (half_lt_self hr)
  obtain ⟨k,hk,h⟩ := ht.exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod h] with a ha
  intro hx
  filter_upwards [ha] with b hb
  have hb' : Tendsto (fun i ↦ f (Probe.splice (k i) (a,b))) atTop (𝓝 1) := by
    change Tendsto _ atTop (𝓝 (f a)) at hb
    simpa only [show f a = 1 from Set.indicator_of_mem hx _] using hb
  filter_upwards [hb'.eventually (lt_mem_nhds zero_lt_one)] with i hi
  by_contra hh
  change 0 < f _ at hi
  simp [f,hh] at hi

end Resample

section Measure

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}
    {f : (I → ℝ) → ℝ} {y : I → ℝ}
    {q : ℕ → X → ℝ} {u : ℕ → X → I → ℝ} {t : ℕ → ℝ} {m e : ℕ}

variable {U : Set (I → ℝ)}

lemma zero_meas (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U) :
    MeasurableSet {z ∈ U | f z = 0} := by
  classical
  have h := hf.continuousOn.measurable_piecewise (g := fun _ ↦ (0:ℝ))
    continuousOn_const hU.measurableSet
  convert hU.measurableSet.inter (measurableSet_eq_fun h
    (measurable_const (a := (0:ℝ)))) using 1
  ext z
  by_cases hz : z ∈ U <;> simp [hz]

variable [BorelSpace X]

def covers (z : I → ℝ) (S : Set (I → ℝ)) (q : X → ℝ) (u : X → I → ℝ) : Set X :=
  {x | u x = q x • ((q x)⁻¹ • u x) ∧ z + (q x)⁻¹ • u x ∈ S}

omit [BorelSpace X] [TopologicalSpace X] in
lemma covers_meas {S : Set (I → ℝ)} (hS : MeasurableSet S) {q : X → ℝ} {u : X → I → ℝ}
    (hq : Measurable q) (hu : Measurable u) (z : I → ℝ) :
    MeasurableSet (covers z S q u) := by
  have hv := hq.inv.smul hu
  exact (measurableSet_eq_fun hu (hq.smul hv)).inter
    ((measurable_const.add hv) hS)

lemma eventual_meas {Y : Type*} [MeasurableSpace Y]
    {S : ℕ → Set Y} (hS : ∀ i, MeasurableSet (S i)) :
    MeasurableSet {x | ∀ᶠ i : ℕ in atTop, x ∈ S i} := by
  have he : {x | ∀ᶠ i : ℕ in atTop, x ∈ S i} = ⋃ n : ℕ, ⋂ i ≥ n, S i := by
    ext x
    simp only [mem_setOf_eq,mem_iUnion,mem_iInter,eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ hS i

omit [BorelSpace X] [TopologicalSpace X] [MeasurableSpace X] [Fintype I] in
lemma cover_step {S : Set (I → ℝ)} {q : X → ℝ} {u : X → I → ℝ}
    {x : X} {z : I → ℝ} (hy : y ∈ S) (hz : z ∈ S) (he : u x = q x • (z-y)) :
    x ∈ covers y S q u := by
  by_cases h : q x = 0
  · simp [covers,he,h,hy]
  simp [covers,he,inv_smul_smul₀ h,hz]

end Measure

section Coding

open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas

variable {A : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    {p : Measure A} [IsProbabilityMeasure p]

variable {I X : Type*} [Fintype I] [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {P : Submodule ℝ (X → ℝ)} {K : Set X}
    {f : (I → ℝ) → ℝ} {y : I → ℝ}
    {q : ℕ → X → ℝ} {u : ℕ → X → I → ℝ} {t : ℕ → ℝ} {m e : ℕ}

variable {U : Set (I → ℝ)}

variable [BorelSpace X]
    {V : (ℕ → A) → X} {Z : (ℕ → A) → I → ℝ}

/-- Every deterministic sequence may be thinned further along
almost every path. The further subsequence can depend on the path. -/
def Charts (p : Measure A) [IsProbabilityMeasure p] (P : Submodule ℝ (X → ℝ))
    (V : (ℕ → A) → X) (Z : (ℕ → A) → I → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ᵐ a ∂iid p,
    ∃ (j : ℕ → ℕ) (q : ℕ → X → ℝ) (u : ℕ → X → I → ℝ) (t : ℕ → ℝ),
      StrictMono j ∧ (∀ i, 0 < t i) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, q i ∈ P) ∧ (∀ i l, (fun x ↦ u i x l) ∈ P) ∧
      Resolves ((iid p).map V) u t ∧ (∀ v, Reaches q u t v) ∧
      ∀ i, ∀ᵐ b ∂iid p,
        u i (V b) = q i (V b) • (Z (Probe.splice (k (j i)) (a,b)) - Z a)

def AnalyticNull (η : Measure (I → ℝ)) (U : Set (I → ℝ)) : Prop :=
  ∀ f : (I → ℝ) → ℝ, AnalyticOnNhd ℝ f U → (∃ z ∈ U, f z ≠ 0) →
    η {z ∈ U | f z = 0} = 0

/-- An iid coding version of the zero-set lemma. The raw pullbacks
can have singularities on the ambient chart. -/
theorem charts_null (hV : Measurable V) (hZ : Measurable Z)
    (h : Testing ((iid p).map V) P) (hc : Charts p P V Z)
    (hU : IsOpen U) (hC : IsPreconnected U) : AnalyticNull ((iid p).map Z) U := by
  intro f hf hn
  let S := {z ∈ U | f z = 0}
  have hm : MeasurableSet S := zero_meas hU hf
  obtain ⟨k,hk,hx⟩ := resampling p (hZ hm)
  rw [Measure.map_apply hZ hm]
  have habs : ∀ᵐ a ∂iid p, a ∉ Z ⁻¹' S := by
    filter_upwards [hx,hc k hk] with a ha hg
    intro hy
    obtain ⟨j,q,u,t,hj,ht,ht',hq,hu,hb,hr,hz⟩ := hg
    apply obstruction h ht ht' hq hu hb hr hU hC hy.1 hf hn
    have hl : ∀ᵐ x ∂(iid p).map V,
        ∀ᶠ i : ℕ in atTop, x ∈ covers (Z a) S (q i) (u i) := by
      have hcov (i : ℕ) := covers_meas hm (h.cont _ (hq i)).measurable
        (show Measurable (u i) from measurable_pi_lambda _ fun l ↦
          (h.cont _ (hu i l)).measurable) (Z a)
      apply (ae_map_iff hV.aemeasurable (eventual_meas hcov)).mpr
      filter_upwards [ha hy,ae_all_iff.mpr hz] with b h₁ h₂
      filter_upwards [hj.tendsto_atTop.eventually h₁] with i hi
      exact cover_step hy hi (h₂ i)
    filter_upwards [hl] with x hx'
    filter_upwards [hx'] with i hi
    exact ⟨_,hi.1,hi.2.2⟩
  simpa using (ae_iff.mp habs)

end Coding

end LocalTest.Masked.Jets
end
