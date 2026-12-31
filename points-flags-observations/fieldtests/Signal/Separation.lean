import Fibres.Reference

/-! # Separating the predicted law by a bounded Lipschitz test -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Signal
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions

section Offsets

variable {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]

/-- A conditional event may depend on the record too. -/
def chance (κ : Kernel Y A) (s : Set (Y × A)) (y : Y) : ℝ :=
  (κ y).real (Prod.mk y ⁻¹' s)

theorem chance_m (κ : Kernel Y A) [IsMarkovKernel κ]
    {s : Set (Y × A)} (hs : MeasurableSet s) : Measurable (chance κ s) :=
  (Kernel.measurable_kernel_prodMk_left (κ := κ) hs).ennreal_toReal

theorem chance_range (κ : Kernel Y A) [IsMarkovKernel κ]
    (s : Set (Y × A)) (y : Y) : chance κ s y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa using measureReal_mono (μ := κ y) (subset_univ (Prod.mk y ⁻¹' s))

def offset (κ : Kernel Y A) (s : Set (Y × A)) (z : Y × A) : ℝ :=
  s.indicator 1 z - chance κ s z.1

lemma offset_m (κ : Kernel Y A) [IsMarkovKernel κ]
    {s : Set (Y × A)} (hs : MeasurableSet s) : Measurable (offset κ s) :=
  (measurable_one.indicator hs).sub ((chance_m κ hs).comp measurable_fst)

lemma offset_bound (κ : Kernel Y A) [IsMarkovKernel κ]
    (s : Set (Y × A)) (z : Y × A) : |offset κ s z| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := chance_range κ s z.1
  unfold offset
  rw [abs_le]
  by_cases h : z ∈ s <;> simp only [indicator, h, if_true, if_false, Pi.one_apply] <;>
    constructor <;> linarith

lemma sample_event (κ : Kernel Y A) [IsMarkovKernel κ]
    {s : Set (Y × A)} (hs : MeasurableSet s) (y : Y) :
    (∫ b, s.indicator (1 : Y × A → ℝ) (y,b) ∂κ y) = chance κ s y := by
  have he : (fun b ↦ s.indicator (1 : Y × A → ℝ) (y,b)) =
      (Prod.mk y ⁻¹' s).indicator (1 : A → ℝ) := by
    ext b
    by_cases h : (y,b) ∈ s <;> simp [h]
  rw [he]
  exact integral_indicator_one (hs.preimage (measurable_const.prodMk measurable_id))

lemma centered (κ : Kernel Y A) [IsMarkovKernel κ]
    {s : Set (Y × A)} (hs : MeasurableSet s) (y : Y) :
    (∫ b, offset κ s (y,b) ∂κ y) = 0 := by
  have hi : Integrable (fun b ↦ s.indicator (1 : Y × A → ℝ) (y,b)) (κ y) := by
    refine Integrable.of_bound ((measurable_one.indicator hs).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 ?_
    filter_upwards with b
    by_cases h : (y,b) ∈ s <;> simp [h]
  simp only [offset, integral_sub hi (integrable_const _), sample_event κ hs,
    integral_const, probReal_univ, one_smul, sub_self]

lemma weigh (ρ : Measure Y) [IsProbabilityMeasure ρ] (κ : Kernel Y A) [IsMarkovKernel κ]
    {s : Set (Y × A)} (hs : MeasurableSet s) {f : Y → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) :
    (∫ z, s.indicator 1 z * f z.1 ∂ρ ⊗ₘ κ) = ∫ y, chance κ s y * f y ∂ρ := by
  have hi : Integrable (fun z ↦ s.indicator 1 z * f z.1) (ρ ⊗ₘ κ) := by
    refine Integrable.of_bound ((measurable_one.indicator hs).mul
      (hf.comp measurable_fst)).aestronglyMeasurable 1 ?_
    filter_upwards with z
    by_cases h : z ∈ s <;> simp [h, Real.norm_eq_abs, hb]
  rw [Measure.integral_compProd hi]
  simp only [integral_mul_const, sample_event κ hs]

end Offsets

section Rectangles

variable {B : Type*} [MeasurableSpace B]

/-- Half-line discrepancies in the second coordinate suffice. -/
lemma half_lines {P Q : Measure (B × ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hne : P ≠ Q) :
    ∃ (s : Set B) (t : ℝ), MeasurableSet s ∧
      P.real (s ×ˢ Iic t) ≠ Q.real (s ×ˢ Iic t) := by
  by_contra! h
  apply hne
  refine Measure.ext_prod fun {s u} hs hu ↦ ?_
  have H (ρ : Measure (B × ℝ)) (U : Set ℝ) (hU : MeasurableSet U) :
      ((ρ.restrict (s ×ˢ univ)).map Prod.snd) U = ρ (s ×ˢ U) := by
    rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply
      (hU.preimage measurable_snd)]
    congr 1
    ext x
    simp [and_comm]
  have K : (P.restrict (s ×ˢ univ)).map Prod.snd =
      (Q.restrict (s ×ˢ univ)).map Prod.snd := by
    apply Measure.ext_of_Iic
    intro t
    rw [H _ _ measurableSet_Iic, H _ _ measurableSet_Iic]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h s t hs)
  rw [← H P u hu, ← H Q u hu, K]

lemma rectangle (P : Measure (B × ℝ)) {s : Set B} (hs : MeasurableSet s) (t : ℝ) :
    P.real (s ×ˢ Iic t) =
    ∫ z, s.indicator 1 z.1 * (Iic t).indicator (1 : ℝ → ℝ) z.2 ∂P := by
  rw [← integral_indicator_one (hs.prod measurableSet_Iic)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h₁ : z.1 ∈ s <;> by_cases h₂ : z.2 ∈ Iic t <;>
    simp only [Set.indicator, Set.mem_prod, h₁, h₂, Pi.one_apply] <;> simp

lemma predicted {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (κ : Kernel Y A) [IsMarkovKernel κ]
    (τ : Kernel Y ℝ) [IsMarkovKernel τ]
    {s : Set (Y × A)} (hs : MeasurableSet s) (t : ℝ) :
    ((ρ ⊗ₘ κ) ⊗ₘ τ.comap Prod.fst (measurable_fst (β := A))).real (s ×ˢ Iic t) =
      ∫ z, chance κ s z.1 * (Iic t).indicator 1 z.2 ∂ρ ⊗ₘ τ := by
  let U : Set (Y × ℝ) := univ ×ˢ Iic t
  have hU : MeasurableSet U := MeasurableSet.univ.prod measurableSet_Iic
  have h₁ := weigh ρ κ hs (chance_m τ hU) (fun y ↦ by
    have h := chance_range τ U y
    exact (abs_of_nonneg h.1).trans_le h.2)
  have h₂ := weigh ρ τ hU (chance_m κ hs) (fun y ↦ by
    have h := chance_range κ s y
    exact (abs_of_nonneg h.1).trans_le h.2)
  have h₃ : (∫ z, chance κ s z.1 * (Iic t).indicator 1 z.2 ∂ρ ⊗ₘ τ) =
      ∫ y, chance κ s y * chance τ U y ∂ρ := by
    simp only [mul_comm (chance τ U _) (chance κ s _)] at h₂
    rw [← h₂]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z.2 ∈ Iic t <;> simp [U, h]
  rw [h₃, ← h₁]
  rw [rectangle _ hs, Measure.integral_compProd]
  · apply integral_congr_ae
    filter_upwards with z
    rw [Kernel.comap_apply, integral_const_mul, integral_indicator_one measurableSet_Iic]
    simp [chance, U, Set.preimage, Iic]
  · refine Integrable.of_bound (((measurable_one.indicator hs).comp measurable_fst).mul
      ((measurable_one.indicator measurableSet_Iic).comp measurable_snd)).aestronglyMeasurable 1 ?_
    filter_upwards with z
    by_cases h : z.1 ∈ s <;> by_cases h' : z.2 ∈ Iic t <;> simp [h, h']

end Rectangles

section Approx

def ramp (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 (max 0 (1 + n * (t-x)))

theorem ramp_m (t : ℝ) (n : ℕ) : Measurable (ramp t n) := by
  unfold ramp
  fun_prop

theorem ramp_bound (t : ℝ) (n : ℕ) (x : ℝ) : |ramp t n x| ≤ 1 := by
  unfold ramp
  exact abs_le.mpr ⟨le_min (by norm_num) (le_max_of_le_left (by norm_num)), min_le_left _ _⟩

lemma ramp_lip (t : ℝ) (n : ℕ) (x y : ℝ) :
    |ramp t n x - ramp t n y| ≤ n * |x-y| := by
  have h := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (Nat.cast_nonneg (α := ℝ) n)
  have h' := mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (Nat.cast_nonneg (α := ℝ) n)
  unfold ramp
  rw [abs_le]
  constructor <;> grind

lemma ramp_limit (t x : ℝ) :
    Tendsto (fun n ↦ ramp t n x) atTop (𝓝 ((Iic t).indicator (1 : ℝ → ℝ) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : x ≤ t
  · filter_upwards with n
    rw [indicator_of_mem (mem_Iic.mpr h), Pi.one_apply, ramp, min_eq_left]
    exact le_max_of_le_right (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr h)))
  · have hp : 0 < x - t := sub_pos.mpr (lt_of_not_ge h)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(x-t)))]
      with n hn
    have hq := (div_le_iff₀ hp).mp hn
    rw [indicator_of_notMem (show x ∉ Iic t from h), ramp, max_eq_left (by linarith),
        min_eq_right (by norm_num)]

lemma detect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d Z : Ω → ℝ} (hd : Measurable d) (hz : Measurable Z) (hb : ∀ x, |d x| ≤ 1)
    (t : ℝ) (hne : (∫ x, d x * (Iic t).indicator 1 (Z x) ∂μ) ≠ 0) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ u, |φ u| ≤ 1) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ u w, |φ u - φ w| ≤ L * |u-w|) ∧
      0 < ∫ x, d x * φ (Z x) ∂μ := by
  have ht : Tendsto (fun n ↦ ∫ x, d x * ramp t n (Z x) ∂μ) atTop
      (𝓝 (∫ x, d x * (Iic t).indicator 1 (Z x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ (hd.mul ((ramp_m t n).comp hz)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (hb _) (abs_nonneg _) (ramp_bound _ _ _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (ramp_limit t (Z x))
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_ne_nhds hne)).exists
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨fun u ↦ -ramp t n u, (ramp_m _ _).neg, fun u ↦ by
      rw [abs_neg]; exact ramp_bound _ _ _, ⟨n, by positivity, fun u w ↦ ?_⟩, ?_⟩
    · rw [neg_sub_neg]
      simpa [abs_sub_comm w u] using ramp_lip t n w u
    · simp only [mul_neg, integral_neg]
      exact neg_pos.mpr hneg
  · exact ⟨_, ramp_m t n, ramp_bound t n, ⟨n, by positivity, ramp_lip t n⟩, hpos⟩

end Approx

section Imbalance

variable {Ω Y A : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}

variable {Z : Ω → ℝ}

lemma discrepancy (hv : Measurable v) (ha : Measurable a) (hz : Measurable Z)
    (hne : ¬Sufficient μ v Z a) :
    ∃ (s : Set (Y × A)) (t : ℝ), MeasurableSet s ∧
      (∫ x, offset (posterior μ v a) s (v x,a x) * (Iic t).indicator 1 (Z x) ∂μ) ≠ 0 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) ((hv.prodMk ha).prodMk hz).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hv.prodMk ha).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  unfold Sufficient at hne
  obtain ⟨s,t,hs,h⟩ := half_lines hne
  refine ⟨s,t,hs,fun he ↦ h ?_⟩
  rw [rectangle _ hs,
    integral_map (f := fun z : (Y × A) × ℝ ↦ s.indicator 1 z.1 * (Iic t).indicator (1 : ℝ → ℝ) z.2)
      ((hv.prodMk ha).prodMk hz).aemeasurable
      (((measurable_one.indicator hs).comp measurable_fst).mul
        ((measurable_one.indicator measurableSet_Iic).comp measurable_snd)).aestronglyMeasurable,
    joint_posterior ha, predicted _ _ _ hs, ← joint_posterior hz,
    integral_map (f := fun z : Y × ℝ ↦ chance (posterior μ v a) s z.1 * (Iic t).indicator 1 z.2)
      (hv.prodMk hz).aemeasurable
      (((chance_m _ hs).comp measurable_fst).mul
        ((measurable_one.indicator measurableSet_Iic).comp measurable_snd)).aestronglyMeasurable]
  apply sub_eq_zero.mp
  simp only [offset, sub_mul] at he
  rw [integral_sub] at he
  · exact he
  · refine Integrable.of_bound (((measurable_one.indicator hs).comp (hv.prodMk ha)).mul
      ((measurable_one.indicator measurableSet_Iic).comp hz)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    by_cases h : (v x,a x) ∈ s <;> by_cases h' : Z x ∈ Iic t <;> simp [h, h']
  · refine Integrable.of_bound (((chance_m _ hs).comp hv).mul
      ((measurable_one.indicator measurableSet_Iic).comp hz)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    obtain ⟨h₁,h₂⟩ := chance_range (posterior μ v a) s (v x)
    by_cases h : Z x ∈ Iic t <;> simp [h, Real.norm_eq_abs, abs_of_nonneg h₁, h₂]

end Imbalance

end Signal
end
