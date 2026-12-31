import FirstCut.Rates

/-! # Kraft weights from spatial covers -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.Directions
open LocalTest.Masked.FirstCut

section Fibre

variable {Y C : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : Y → C}

def fibre (c : Y → C) (a : C) : Set Y := {y | c y = a}

def cost (μ : Measure Y) (c : Y → C) (a : C) := -log (μ.real (fibre c a))

lemma cost_nonneg (μ : Measure Y) [IsProbabilityMeasure μ] (c : Y → C) (a : C) :
    0 ≤ cost μ c a :=
  neg_nonneg.mpr (log_nonpos measureReal_nonneg measureReal_le_one)

lemma fibres_m [MeasurableSpace C] [MeasurableSingletonClass C] (hc : Measurable c) (a : C) : MeasurableSet (fibre c a) :=
  hc (measurableSet_singleton a)

omit [MeasurableSpace Y] in
lemma fibres_disjoint (c : Y → C) :
    Pairwise (Function.onFun Disjoint (fibre c)) :=
  fun _ _ h ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (Eq.trans (Eq.symm h₁) h₂)

omit [MeasurableSpace Y] in
lemma all_fibres (c : Y → C) : ⋃ a, fibre c a = univ :=
  Set.eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨c y,rfl⟩

lemma prob_total [MeasurableSpace C] [MeasurableSingletonClass C] [Countable C] (hc : Measurable c) : (∑' a, μ (fibre c a)) = 1 := by
  rw [← measure_iUnion (fibres_disjoint c) (fibres_m hc),all_fibres,measure_univ]

lemma sampled_pos [Countable C] (μ : Measure Y) [IsProbabilityMeasure μ] (c : Y → C) :
    ∀ᵐ y ∂μ, 0 < μ.real (fibre c (c y)) := by
  let V (a : C) := if μ (fibre c a) = 0 then fibre c a else ∅
  have h : μ (⋃ a, V a) = 0 := by
    apply measure_iUnion_null
    intro a
    unfold V
    split
    · assumption
    exact measure_empty
  rw [ae_iff]
  refine measure_mono_null ?_ h
  intro y hy
  have he : μ (fibre c (c y)) = 0 := by
    by_contra hn
    exact hy (ENNReal.toReal_pos hn (measure_ne_top _ _))
  refine mem_iUnion.mpr ⟨c y,?_⟩
  unfold V
  rw [if_pos he]
  rfl

lemma exact_weight {a : C} (h : 0 < μ.real (fibre c a)) :
    mass (-cost μ c a) = μ (fibre c a) := by
  rw [mass,cost,neg_neg,exp_log h,ofReal_measureReal]

lemma atom_fee [MeasurableSpace C] [MeasurableSingletonClass C]
    (μ : Measure Y) [IsProbabilityMeasure μ] (hc : Measurable c) (a : C) :
    ∫⁻ y in fibre c a, mass (cost μ c (c y)) ∂μ ≤ 1 := by
  have he : ∫⁻ y in fibre c a, mass (cost μ c (c y)) ∂μ =
      mass (cost μ c a) * μ (fibre c a) := by
    rw [← setLIntegral_const]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (fibres_m hc a)] with y hy
    rw [show c y = a from hy]
  rw [he]
  by_cases h : μ (fibre c a) = 0
  · simp [h]
  have hpos : 0 < μ.real (fibre c a) := ENNReal.toReal_pos h (measure_ne_top _ _)
  rw [← exact_weight hpos, mass_mul,add_neg_cancel,mass,exp_zero,ENNReal.ofReal_one]

end Fibre

section Code

variable {Y F : Type*} [MeasurableSpace Y] [MeasurableSpace F] [MeasurableSingletonClass F]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → F} {s t : Set Y}
    {ℓ : ℝ} {b : Y → ℝ}

/-- For each word and coarse input cell one can use a different code.
One extra label may be used for an exceptional chart. -/
def codeSum (μ : Measure Y) (f : Y → F) (b : Y → ℝ) (s : Set Y) :=
  ∫⁻ y in s, mass (cost μ f (f y) - b y) ∂μ

theorem listed_cost (hf : Measurable f) (hs : MeasurableSet s) (L : Finset F)
    (hh : ∀ y ∈ s, f y ∈ L) (hb : ∀ y ∈ s, ℓ ≤ b y) :
    codeSum μ f b s ≤ mass (-ℓ) * L.card := by
  have hsub : s ⊆ ⋃ a ∈ L, fibre f a :=
    fun y hy ↦ mem_iUnion₂.mpr ⟨_,hh y hy,rfl⟩
  have hpair : (↑L : Set F).PairwiseDisjoint (fibre f) :=
    fun _ _ _ _ h ↦ fibres_disjoint f h
  calc
    _ ≤ ∫⁻ y in s, mass (-ℓ) * mass (cost μ f (f y)) ∂μ := by
      unfold codeSum
      refine setLIntegral_mono' hs ?_
      intro y hy
      rw [mass_mul]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith only [hb y hy]))
    _ ≤ ∫⁻ y in ⋃ a ∈ L, fibre f a, mass (-ℓ) * mass (cost μ f (f y)) ∂μ :=
      lintegral_mono_set hsub
    _ ≤ _ := by
      rw [lintegral_const_mul' (mass (-ℓ)) _ ENNReal.ofReal_ne_top,
        lintegral_biUnion_finset hpair (fun a _ ↦ fibres_m hf a)]
      apply mul_le_mul_right
      simpa using (Finset.sum_le_card_nsmul L
        (fun a ↦ ∫⁻ y in fibre f a, mass (cost μ f (f y)) ∂μ) 1 (fun a _ ↦ atom_fee μ hf a))

end Code

section Layers

variable {Y F : Type*} [MeasurableSpace Y] [MeasurableSpace F] [MeasurableSingletonClass F]
    {μ : Measure Y} [IsProbabilityMeasure μ] {f : Y → F} {s t : Set Y}
    {ℓ : ℝ} {b : Y → ℝ}

/-- One list with arbitrary real allowance. -/
theorem affordable (hf : Measurable f) (hs : MeasurableSet s)
    (h : ∃ L : Finset F, (L.card : ℝ) ≤ exp ℓ ∧ ∀ y ∈ s, f y ∈ L)
    (hb : ∀ y ∈ s, ℓ ≤ b y) : codeSum μ f b s ≤ 1 := by
  obtain ⟨L,hL,hl⟩ := h
  apply le_trans (listed_cost hf hs L hl hb)
  have ht : (L.card : ℝ≥0∞) ≤ mass ℓ := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hL
  apply le_trans (mul_le_mul_right ht _)
  rw [mass_mul,neg_add_cancel,mass,exp_zero,ENNReal.ofReal_one]

/-- A good chart and a crude exceptional chart can be priced separately.
The extra digit is charged to the input, before taking expectations. -/
theorem two_lists (hf : Measurable f) (hs : MeasurableSet s)
    (ht : MeasurableSet t) {a : ℝ}
    (h : ∃ L : Finset F, (L.card : ℝ) ≤ exp ℓ ∧ ∀ y ∈ s ∩ t, f y ∈ L)
    (h' : ∃ L : Finset F, (L.card : ℝ) ≤ exp a ∧ ∀ y ∈ s ∩ tᶜ, f y ∈ L)
    (hb : ∀ y ∈ s ∩ t, ℓ + log 2 ≤ b y)
    (hb' : ∀ y ∈ s ∩ tᶜ, a + log 2 ≤ b y) :
    codeSum μ f b s ≤ 1 := by
  let c (y : Y) := b y - log 2
  have h₁ : codeSum μ f c (s ∩ t) ≤ 1 := affordable hf (hs.inter ht) h
    (fun y hy ↦ le_sub_iff_add_le.mpr (hb y hy))
  have h₂ : codeSum μ f c (s ∩ tᶜ) ≤ 1 := affordable hf (hs.inter ht.compl) h'
    (fun y hy ↦ le_sub_iff_add_le.mpr (hb' y hy))
  have hx : codeSum μ f c s ≤ 1+1 := by
    unfold codeSum
    conv_lhs => rw [← inter_union_compl s t]
    exact (lintegral_union_le _ _ _).trans (add_le_add h₁ h₂)
  have he : codeSum μ f c s = 2 * codeSum μ f b s := by
    unfold codeSum
    rw [← lintegral_const_mul' 2 _ (by finiteness)]
    apply lintegral_congr
    intro y
    rw [show cost μ f (f y) - c y = log 2 + (cost μ f (f y) - b y) by unfold c; ring,
      ← mass_mul,mass,exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [he] at hx
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)).mp
  exact hx.trans_eq (by norm_num)

end Layers

section Kraft

variable {Y W C F : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace C] [Countable C] [MeasurableSingletonClass C]
    [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F]
    {μ : Measure Y} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {P : Measure (W × Y)} [IsProbabilityMeasure P]
    {c : Y → C} {f : Y → F} {b : W × Y → ℝ} {t : W × Y → C}

def predicted (μ : Measure Y) (c : Y → C) (f : Y → F)
    (t : W × Y → C) (b : W × Y → ℝ) (p : W × Y) : ℝ≥0∞ :=
  μ (fibre c (t p)) * mass (cost μ f (f p.2) - b p)

omit [IsProbabilityMeasure μ] in
theorem predicted_m (hf : Measurable f) (ht : Measurable t) (hb : Measurable b) :
    Measurable (predicted μ c f t b) :=
  ((measurable_of_countable (fun z ↦ μ (fibre c z))).comp ht).mul
    (((((measurable_of_countable (cost μ f)).comp hf).comp measurable_snd).sub
      hb).exp.ennreal_ofReal)

theorem kraft (hc : Measurable c) (hf : Measurable f) (ht : Measurable t)
    (hb : Measurable b)
    (hk : ∀ᵐ w ∂ν, ∀ z : C, codeSum μ f (fun y ↦ b (w,y)) {y | t (w,y) = z} ≤ 1) :
    ∫⁻ p, predicted μ c f t b p ∂ν.prod μ ≤ 1 := by
  rw [lintegral_prod _ (predicted_m hf ht hb).aemeasurable]
  apply le_trans _ (show (∫⁻ _w, (1:ℝ≥0∞) ∂ν) ≤ 1 by simp)
  apply lintegral_mono_ae
  filter_upwards [hk] with w hw
  let k (y : Y) := t (w,y)
  have hm : Measurable k := ht.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ y in ⋃ z, fibre k z, predicted μ c f t b (w,y) ∂μ := by
      rw [all_fibres,Measure.restrict_univ]
    _ ≤ ∑' z, μ (fibre c z) := by
      rw [lintegral_iUnion (fibres_m hm) (fibres_disjoint k)]
      apply ENNReal.tsum_le_tsum
      intro z
      calc
        _ = ∫⁻ y in fibre k z, μ (fibre c z) * mass (cost μ f (f y) - b (w,y)) ∂μ := by
          apply setLIntegral_congr_fun (fibres_m hm z)
          intro y hy
          dsimp only [predicted]
          rw [show t (w,y) = z from hy]
        _ ≤ _ := by
          rw [lintegral_const_mul' (μ (fibre c z)) _ (measure_ne_top _ _)]
          exact (mul_le_mul_right (hw z) _).trans_eq (mul_one _)
    _ = 1 := prob_total hc

end Kraft

end LocalTest.Masked.Directions
end
