import Infinity.Applications

/-! # Two conditional samples and arbitrary finite lists -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Redraw

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {c : B → C} {w : Ω → W}

/-- After seeing the first sample, draw a fresh reading from its conditional law. -/
def redraw (μ : Measure Ω) [IsProbabilityMeasure μ] (hb : Measurable b) (w : Ω → W) :=
  μ ⊗ₘ (posterior μ b w).comap b hb

instance (hb : Measurable b) : IsProbabilityMeasure (redraw μ hb w) := by
  unfold redraw
  infer_instance

theorem redraw_kl (hb : Measurable b) (hc : Measurable c) (hw : Measurable w) :
    klDiv (redraw μ hb w) (redraw μ (hc.comp hb) w) = relative μ b w hc := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  let P := posterior μ b w
  let Q := (posterior μ (c ∘ b) w).comap c hc
  unfold relative given redraw
  rw [joint_posterior hw,full_conditional,full_conditional,lintegral_map (measured_kl P Q) hb]
  rfl

/-- The KL identity at a cut. Both sides may be infinite. -/
theorem comparison [StandardBorelSpace C] [StandardBorelSpace B] [Nonempty B]
    (hb : Measurable b) (hc : Measurable c) (hw : Measurable w) :
    klDiv (redraw μ hb w) (redraw μ (hc.comp hb) w) = excess μ (c ∘ b) w b := by
  let k := posterior μ (c ∘ b) w
  have hz : given μ (c ∘ b) w k = 0 := by
    rw [given,joint_posterior hw,klDiv_self]
  rw [redraw_kl hb hc hw,relative,refine_factor hb hw hc
    (ae_of_all μ fun _ ↦ rfl : ∀ᵐ x ∂μ, c (b x) = (c ∘ b) x),given_gap hb,hz,zero_add]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem project (hb : Measurable b) (hw : Measurable w) :
    (redraw μ hb id).map (Prod.map id w) = redraw μ hb w := by
  unfold redraw
  rw [map_output _ _ hw]
  refine Measure.compProd_congr ?_
  filter_upwards [ae_of_ae_map hb.aemeasurable
    (posterior_map (μ := μ) hb measurable_id hw)] with x hx
  simp only [Kernel.map_apply _ hw,Kernel.comap_apply]
  exact (hx.trans (Kernel.map_apply _ hw _)).symm

end Redraw

section Twins

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω B C W : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {c : B → C} {w : Ω → W}

variable [StandardBorelSpace Ω] [Nonempty Ω]

lemma left_law (hb : Measurable b) :
    MeasurePreserving Prod.fst (redraw μ hb id) μ :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

lemma joint_law (hb : Measurable b) :
    (redraw μ hb id).map (fun p ↦ (b p.1,p.2)) = μ.map (fun x ↦ (b x,x)) :=
  (change_record μ (posterior μ b id) hb).trans (joint_posterior measurable_id).symm

lemma right_law (hb : Measurable b) :
    MeasurePreserving Prod.snd (redraw μ hb id) μ := by
  refine ⟨measurable_snd,?_⟩
  have h := congrArg Measure.snd (joint_law (μ := μ) hb)
  rw [Measure.snd_map_prodMk (show Measurable (fun p : Ω × Ω ↦ b p.1) from
    hb.comp measurable_fst),Measure.snd_map_prodMk hb] at h
  exact h.trans (Measure.map_id (μ := μ))

lemma shared [StandardBorelSpace B] (hb : Measurable b) :
    ∀ᵐ p ∂redraw μ hb id, b p.2 = b p.1 := by
  letI := upgradeStandardBorel B
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hb.comp measurable_snd) (hb.comp measurable_fst))
  exact ae_of_ae_map hb.aemeasurable (Typical.posterior_here μ hb)

/-- A pointwise decoder, with a deterministic value even off the good fibres.
Exponentiation allows unbounded readings without Bochner integrability. -/
def decode (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → B) (d : Ω → ℝ) (y : B) : ℝ :=
  log (∫⁻ x, ENNReal.ofReal (exp (d x)) ∂posterior μ b id y).toReal

lemma measurable_decode {d : Ω → ℝ} (hd : Measurable d) :
    Measurable (decode μ b d) :=
  (hd.exp.ennreal_ofReal.lintegral_kernel (κ := posterior μ b id)).ennreal_toReal.log

theorem read_of_twins (hb : Measurable b) {d : Ω → ℝ}
    (h : ∀ᵐ p ∂redraw μ hb id, d p.2 = d p.1) :
    ∀ᵐ x ∂μ, decode μ b d (b x) = d x := by
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with x hx
  have e : (∫⁻ y, ENNReal.ofReal (exp (d y)) ∂posterior μ b id (b x)) =
      ∫⁻ _y, ENNReal.ofReal (exp (d x)) ∂posterior μ b id (b x) := by
    apply lintegral_congr_ae
    filter_upwards [hx] with y hy
    exact congrArg (fun u ↦ ENNReal.ofReal (exp u)) hy
  rw [decode,e,lintegral_const,measure_univ,mul_one,ENNReal.toReal_ofReal (exp_pos _).le,log_exp]

end Twins

section Thin

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω C W : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace W] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set (Ω × W)} {g : Ω → C} {α : ℝ≥0∞} (K : Kernel C W) [IsMarkovKernel K]

def part (E : Set (Ω × W)) (g : Ω → C) (i : C) :=
  {z ∈ E | g z.1 = i}

theorem fixed (hg : Measurable g) (he : MeasurableSet E) (i : C)
    (h : ∀ w, μ {x | (x,w) ∈ E ∧ g x = i} ≤ α) :
    (μ ⊗ₘ K.comap g hg) (part E g i) ≤ α := by
  have hm : MeasurableSet (part E g i) :=
    he.inter ((hg.comp measurable_fst) (measurableSet_singleton i))
  have hj : (μ ⊗ₘ K.comap g hg) (part E g i) = (μ.prod (K i)) (part E g i) := by
    rw [Measure.compProd_apply hm,Measure.prod_apply hm]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.comap_apply]
    by_cases hx : g x = i
    · rw [hx]
    have h0 : Prod.mk x ⁻¹' part E g i = ∅ := by ext w; simp [part,hx]
    rw [h0,measure_empty,measure_empty]
  rw [hj,Measure.prod_apply_symm hm]
  exact (lintegral_mono (g := fun _ ↦ α) h).trans_eq (by
    rw [lintegral_const,measure_univ,mul_one])

/-- The list is chosen separately in each fibre. No measurable enumeration
and no conditional small-ball bound given the list entry are required. -/
theorem thin (hg : Measurable g) (he : MeasurableSet E) (F : Finset C)
    (hl : ∀ᵐ x ∂μ, ∀ w, (x,w) ∈ E → g x ∈ F)
    (h : ∀ i ∈ F, ∀ w, μ {x | (x,w) ∈ E ∧ g x = i} ≤ α) :
    (μ ⊗ₘ K.comap g hg) E ≤ F.card * α := by
  let P := μ ⊗ₘ K.comap g hg
  have hm : P.map Prod.fst = μ := Measure.fst_compProd _ _
  have hx : ∀ᵐ x ∂P.map Prod.fst, ∀ w, (x,w) ∈ E → g x ∈ F := by rwa [hm]
  have hE : E ≤ᵐ[P] ⋃ i ∈ F, part E g i := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hx] with z hz
    intro h'
    exact mem_iUnion₂.mpr ⟨_,hz z.2 h',h',rfl⟩
  apply (measure_mono_ae hE).trans
  apply (measure_biUnion_finset_le F (part E g)).trans
  refine (Finset.sum_le_sum fun i hi ↦ fixed K hg he i (h i hi)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]

end Thin

section Fibre

open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost FlagRecovery.PositionTail

variable {Ω C W : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace W] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set (Ω × W)} {g : Ω → C} {α : ℝ≥0∞} (K : Kernel C W) [IsMarkovKernel K]

variable {V : Type*} [MeasurableSpace V] [StandardBorelSpace Ω] [Nonempty Ω]
    {v : Ω → V} {l : ℝ≥0∞}

/-- In each fibre of v we can afford a list of possible g's and a uniform
bound on the sections obtained by fixing each prediction and label. -/
def Listed (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → V) (g : Ω → C)
    (E : Set (Ω × W)) (l α : ℝ≥0∞) : Prop :=
  ∀ᵐ z ∂μ.map v, ∃ F : Finset C, F.card ≤ l ∧
    (∀ᵐ x ∂posterior μ v id z, ∀ w, (x,w) ∈ E → g x ∈ F) ∧
    (∀ i ∈ F, ∀ w, posterior μ v id z {x | (x,w) ∈ E ∧ g x = i} ≤ α)

theorem average (hv : Measurable v) (hg : Measurable g) (he : MeasurableSet E)
    (h : Listed μ v g E l α) : (μ ⊗ₘ K.comap g hg) E ≤ l * α := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hv.aemeasurable
  have hh := Mask.posterior_on μ hv
    (Kernel.measurable_kernel_prodMk_left (κ := K.comap g hg) he) MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,Measure.restrict_univ] at hh
  rw [Measure.compProd_apply he,← hh]
  refine (lintegral_mono_ae (g := fun _ ↦ l * α) ?_).trans_eq (by
    rw [lintegral_const,measure_univ,mul_one])
  filter_upwards [h] with z hz
  obtain ⟨F,hf,hg',hs⟩ := hz
  rw [← Measure.compProd_apply he]
  exact (thin K hg he F hg' hs).trans (mul_le_mul_left hf _)

end Fibre

end LocalTest.Masked.CutRecovery
end
