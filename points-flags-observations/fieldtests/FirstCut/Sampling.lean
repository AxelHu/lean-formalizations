import CutRecovery.Point

/-! # Filtered comparison by sampled likelihood -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.FirstCut
open LocalTest.Masked.CutRecovery

section Lift

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

/-- A one-sided likelihood bound on good word-point pairs. -/
def Ceiling (μ : Measure Ω) (b : Ω → B) (w : Ω → W)
    (S : Set Ω) (ν : Measure W) (M : ℝ≥0∞) : Prop :=
  (μ.restrict S).map (fun x ↦ (b x,w x)) ≤ M • (μ.map b).prod ν

def probability (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B)
    (E : Set (Ω × W)) (t : B × W) :=
  posterior μ b id t.1 {x | (x,t.2) ∈ E}

lemma probability_m (he : MeasurableSet E) :
    Measurable (probability μ b E) := by
  let K : Kernel (B × W) Ω := (posterior μ b id).comap (Prod.fst : B × W → B) measurable_fst
  have h : Measurable fun p : (B × W) × Ω ↦ (p.2,p.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (h he)

/-- Averaging the test with an independent word gives the product law,
regardless of the conditional point law. -/
lemma average (hb : Measurable b) (he : MeasurableSet E) :
    (∫⁻ t, probability μ b E t ∂(μ.map b).prod ν) = (μ.prod ν) E := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  rw [lintegral_prod_symm _ (probability_m he).aemeasurable,Measure.prod_apply_symm he]
  refine lintegral_congr fun a ↦ ?_
  let S := (fun x : Ω ↦ (x,a)) ⁻¹' E
  have hs : MeasurableSet S := (measurable_id.prodMk measurable_const) he
  have h := Mask.posterior_on μ hb (measurable_one.indicator hs) MeasurableSet.univ
  simp only [preimage_univ,Measure.restrict_univ,lintegral_indicator_one hs] at h
  exact h

theorem lift (hb : Measurable b) (hw : Measurable w)
    (hs : MeasurableSet S) (he : MeasurableSet E) (hc : Ceiling μ b w S ν M) :
    redraw μ hb id {p | p.1 ∈ S ∧ (p.2,w p.1) ∈ E} ≤ M * (μ.prod ν) E := by
  let f := probability μ b E
  have hf : Measurable f := probability_m he
  have hg : Measurable fun p : Ω × Ω ↦ (p.2,w p.1) :=
    measurable_snd.prodMk (hw.comp measurable_fst)
  have ht : MeasurableSet {p : Ω × Ω | p.1 ∈ S ∧ (p.2,w p.1) ∈ E} :=
    (measurable_fst hs).inter (hg he)
  rw [redraw,Measure.compProd_apply ht]
  have h : (∫⁻ x in S, f (b x,w x) ∂μ) ≤ M * (μ.prod ν) E := by
    rw [← lintegral_map hf (hb.prodMk hw)]
    refine (lintegral_mono' hc (le_refl f)).trans_eq ?_
    rw [lintegral_smul_measure,smul_eq_mul]
    exact congrArg (M * ·) (average hb he)
  apply le_trans _ h
  rw [← lintegral_indicator hs]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp only [Kernel.comap_apply,preimage_setOf_eq,hx,true_and,
      indicator_of_mem hx]
    exact le_rfl
  simp [hx,Set.preimage,Set.indicator]

end Lift

section Likelihood

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

section Trimming
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {f : X → Z}
    {p : Measure X} [IsProbabilityMeasure p] {q : Measure Z} [IsProbabilityMeasure q]
    {A : Set X}

/-- Only an upper density estimate along retained true samples is needed. -/
lemma trimmed (hf : Measurable f) (h : p.map f ≪ q)
    (hd : ∀ᵐ x ∂p, x ∈ A → (p.map f).rnDeriv q (f x) ≤ M) :
    (p.restrict A).map f ≤ M • q := by
  haveI := Measure.isProbabilityMeasure_map (μ := p) hf.aemeasurable
  let D := {z | (p.map f).rnDeriv q z ≤ M}
  have hm : MeasurableSet D :=
    measurableSet_le (Measure.measurable_rnDeriv _ _) measurable_const
  apply Measure.le_iff.mpr
  intro E he
  rw [Measure.map_apply hf he,Measure.restrict_apply (hf he),Measure.smul_apply,smul_eq_mul]
  have hx : p (f ⁻¹' E ∩ A) ≤ p.map f (E ∩ D) := by
    rw [Measure.map_apply hf (he.inter hm)]
    apply measure_mono_ae
    filter_upwards [hd] with x hx
    exact fun h' ↦ ⟨h'.1,hx h'.2⟩
  apply hx.trans
  rw [← Measure.setLIntegral_rnDeriv h]
  refine (lintegral_mono_ae (g := fun _ ↦ M) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (he.inter hm)] with z hz
    exact hz.2
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact mul_le_mul_right (measure_mono inter_subset_left) _
end Trimming

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem ceiling_of_density (hb : Measurable b) (hw : Measurable w)
    (ha : μ.map (fun x ↦ (b x,w x)) ≪ (μ.map b).prod ν)
    (hd : ∀ᵐ x ∂μ, x ∈ S →
      (μ.map (fun y ↦ (b y,w y))).rnDeriv ((μ.map b).prod ν) (b x,w x) ≤ M) :
    Ceiling μ b w S ν M := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  exact trimmed (hb.prodMk hw) ha hd

end Likelihood

section Weight

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I}
    {u v l α β : ℝ≥0∞}

/-- Average a local estimate. Upper and lower masses only have to be
compared for fibres which actually contribute to the event. -/
theorem reweight (hw : Measurable w) {D C : Set Ω}
    (hd : MeasurableSet D) (hc : MeasurableSet C)
    (h : ∀ᵐ a ∂μ.map w,
      posterior μ w id a D ≤ u * posterior μ w id a C) :
    μ D ≤ u * μ C := by
  have total {A : Set Ω} (ha : MeasurableSet A) :
      (∫⁻ a, posterior μ w id a A ∂μ.map w) = μ A := by
    have h0 := Mask.posterior_on μ hw (measurable_one.indicator ha) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ,lintegral_indicator_one ha] using h0
  rw [← total hd,← total hc,← lintegral_const_mul _ (Kernel.measurable_coe _ hc)]
  exact lintegral_mono_ae h

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- A bound α on the unnormalized thin slice, and a lower bound 1/v
on the cell mass for retained points, give the relative price α v. -/
lemma fraction (ξ : Measure Ω) [IsProbabilityMeasure ξ] {D C : Set Ω}
    (h : ξ D ≤ α) (hc : ∀ᵐ x ∂ξ, x ∈ D → 1 ≤ v * ξ C) :
    ξ D ≤ α * v * ξ C := by
  by_cases hz : ξ D = 0
  · rw [hz]
    exact zero_le _
  have hl : 1 ≤ v * ξ C := by
    by_contra hn
    apply hz
    rw [ae_iff] at hc
    refine measure_mono_null ?_ hc
    exact fun _ hx hf ↦ hn (hf hx)
  rw [mul_assoc]
  exact h.trans (le_mul_of_one_le_right' hl)

lemma price (hw : Measurable w) {D C : Set Ω}
    (hd : MeasurableSet D) (hc : MeasurableSet C)
    (hi : ∀ᵐ a ∂μ.map w, posterior μ w id a D ≤ α ∧
      ∀ᵐ x ∂posterior μ w id a, x ∈ D → 1 ≤ v * posterior μ w id a C)
    (hu : μ C ≤ β) : μ D ≤ α * v * β := by
  refine le_trans (reweight hw hd hc ?_) (mul_le_mul_right hu (α * v))
  filter_upwards [hi] with a ha
  exact fraction _ ha.1 ha.2

end Weight

section Partition

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I}
    {u v l α β : ℝ≥0∞}

def slice (E : Set (Ω × W)) (g : Ω → I) (z : W) (i : I) :=
  {x | (x,z) ∈ E ∧ g x = i}

def cell (g : Ω → I) (i : I) := {x | g x = i}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma cell_m (hg : Measurable g) (i) : MeasurableSet (cell g i) := hg (measurableSet_singleton _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma slice_m (he : MeasurableSet E) (hg : Measurable g) (z i) :
    MeasurableSet (slice E g z i) :=
  ((measurable_id.prodMk measurable_const) he).inter (cell_m hg i)

/-- For each second word, a list of cells containing every possible match.
The first posterior only conditions on the first word. -/
def Patches (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → W) (g : Ω → I)
    (E : Set (Ω × W)) (l v α β : ℝ≥0∞) : Prop :=
  ∀ z : W, ∃ A : Finset I, A.card ≤ l ∧ (∀ x, (x,z) ∈ E → g x ∈ A) ∧
    ∀ i ∈ A, μ (cell g i) ≤ β ∧ ∀ᵐ a ∂μ.map w,
      posterior μ w id a (slice E g z i) ≤ α ∧
      ∀ᵐ x ∂posterior μ w id a, x ∈ slice E g z i → 1 ≤ v * posterior μ w id a (cell g i)

theorem independent (hw : Measurable w) (hg : Measurable g) (he : MeasurableSet E)
    (h : Patches μ w g E l v α β) :
    (μ.prod ν) E ≤ l * (α * v * β) := by
  rw [Measure.prod_apply_symm he]
  refine (lintegral_mono (g := fun _ ↦ l * (α * v * β)) ?_).trans_eq (by
    rw [lintegral_const,measure_univ,mul_one])
  intro z
  obtain ⟨A,hl,hs,ha⟩ := h z
  have hx : (fun x ↦ (x,z)) ⁻¹' E ⊆ ⋃ i ∈ A, slice E g z i :=
    fun x h ↦ mem_iUnion₂.mpr ⟨_,hs x h,h,rfl⟩
  apply (measure_mono hx).trans
  apply (measure_biUnion_finset_le A _).trans
  apply (Finset.sum_le_sum fun i hi ↦ price hw (slice_m he hg z i)
    (cell_m hg i) (ha i hi).2 (ha i hi).1).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left hl _

end Partition

section Compare

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I}
    {u v l α β : ℝ≥0∞}

/-- The two samples are conditionally independent at an exact point.
Compare only one of the two prefixes to an independent word. -/
theorem difference [StandardBorelSpace B] (hb : Measurable b) (hw : Measurable w)
    (hg : Measurable g) (hs : MeasurableSet S) (he : MeasurableSet E)
    (hc : Ceiling μ b w S ν M) (hp : Patches μ w g E l v α β)
    {A : Set (Ω × Ω)}
    (hh : ∀ x ∈ S, ∀ y ∈ S, b x = b y → (y,x) ∈ A → (x,w y) ∈ E) :
    redraw μ hb id A ≤ μ Sᶜ + μ Sᶜ + M * (l * (α * v * β)) := by
  let P := redraw μ hb id
  let D : Set (Ω × Ω) := Prod.fst ⁻¹' Sᶜ ∪ Prod.snd ⁻¹' Sᶜ
  let Z := {p : Ω × Ω | p.1 ∈ S ∧ (p.2,w p.1) ∈ E}
  have ha : A ≤ᵐ[P] (D ∪ Z : Set (Ω × Ω)) := by
    filter_upwards [shared hb] with p hp
    intro h
    by_cases hx : p.2 ∈ S
    · by_cases hy : p.1 ∈ S
      · exact Or.inr ⟨hy,hh p.2 hx p.1 hy hp h⟩
      exact Or.inl (Or.inl hy)
    exact Or.inl (Or.inr hx)
  have hD : P D ≤ μ Sᶜ + μ Sᶜ := by
    apply (measure_union_le _ _).trans_eq
    have h1 : P (Prod.fst ⁻¹' Sᶜ) = μ Sᶜ := by
      rw [← Measure.map_apply measurable_fst hs.compl,(left_law (μ := μ) hb).map_eq]
    have h2 : P (Prod.snd ⁻¹' Sᶜ) = μ Sᶜ := by
      rw [← Measure.map_apply measurable_snd hs.compl,(right_law (μ := μ) hb).map_eq]
    rw [h1,h2]
  apply (measure_mono_ae ha).trans
  apply (measure_union_le _ _).trans
  exact add_le_add hD ((lift hb hw hs he hc).trans
    (mul_le_mul_right (independent hw hg he hp) M))

end Compare

section Discard

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B W : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace W] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W} {E : Set (Ω × W)}
    {S : Set Ω} {ν : Measure W} [IsProbabilityMeasure ν] {M : ℝ≥0∞}

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] {g : Ω → I}
    {u v l α β : ℝ≥0∞}

/-- Reciprocal floor on the mass of the observed cell given the word. -/
def kept (μ : Measure Ω) [IsProbabilityMeasure μ] (w : Ω → W)
    (g : Ω → I) (v : ℝ≥0∞) :=
  {x | 1 ≤ v * posterior μ w id (w x) (cell g (g x))}

omit [MeasurableSingletonClass I] in
lemma kept_m [MeasurableEq I] (hw : Measurable w) (hg : Measurable g) (v) :
    MeasurableSet (kept μ w g v) := by
  let D := {z : Ω × Ω | g z.2 = g z.1}
  have hd : MeasurableSet D := measurableSet_eq_fun (hg.comp measurable_snd)
    (hg.comp measurable_fst)
  have h := Kernel.measurable_kernel_prodMk_left (κ := (posterior μ w id).comap w hw) hd
  exact measurableSet_le measurable_const (measurable_const.mul h)

omit [MeasurableSingletonClass I] in
/-- Each cell that fails the floor test has mass below its reciprocal.
The finite list may vary nonmeasurably with the word. -/
theorem discard [StandardBorelSpace W] [MeasurableEq I]
    (hw : Measurable w) (hg : Measurable g) (hs : MeasurableSet S)
    (hl : ∀ a : W, ∃ A : Finset I, A.card ≤ l ∧ ∀ x ∈ S, w x = a → g x ∈ A) :
    μ (S ∩ (kept μ w g v)ᶜ) ≤ l * v⁻¹ := by
  let D := S ∩ (kept μ w g v)ᶜ
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  have hd : MeasurableSet D := hs.inter (kept_m hw hg v).compl
  have ht := Mask.posterior_on μ hw (measurable_one.indicator hd) MeasurableSet.univ
  simp only [preimage_univ,Measure.restrict_univ,lintegral_indicator_one hd] at ht
  change μ D ≤ _
  rw [← ht]
  refine (lintegral_mono_ae (g := fun _ ↦ l * v⁻¹) ?_).trans_eq (by
    rw [lintegral_const,measure_univ,mul_one])
  filter_upwards [Typical.posterior_here μ hw] with a ha
  obtain ⟨A,hA,hf⟩ := hl a
  let ξ := posterior μ w id a
  let G (i : I) := D ∩ {x | w x = a ∧ g x = i}
  have hE : D ≤ᵐ[ξ] ⋃ i ∈ A, G i := by
    filter_upwards [ha] with x hx
    exact fun h ↦ mem_iUnion₂.mpr ⟨_,hf x h.1 hx,h,hx,rfl⟩
  have hsmall (i) : ξ (G i) ≤ v⁻¹ := by
    rcases (G i).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [he,measure_empty]
      exact zero_le _
    have hn : ¬1 ≤ v * posterior μ w id (w x) (cell g (g x)) := hx.1.2
    rw [hx.2.1,hx.2.2,mul_comm] at hn
    apply le_trans _ (ENNReal.le_inv_iff_mul_le.mpr (lt_of_not_ge hn).le)
    exact measure_mono fun _ hy ↦ hy.2.2
  apply (measure_mono_ae hE).trans
  apply (measure_biUnion_finset_le A G).trans
  apply (Finset.sum_le_sum fun i _ ↦ hsmall i).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left hA _

end Discard

end LocalTest.Masked.FirstCut
end
