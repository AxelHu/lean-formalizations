import Likelihood.Entropy

/-! # A measurable experiment across the reference flags -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Likelihood
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u

section ExchangeRef

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

theorem independent_kl (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    klDiv (ν.prod P) (ν.prod Q) = klDiv P Q := by
  rw [← embed_kl (MeasurableEquiv.prodComm (α := Ξ) (β := B)).measurableEmbedding]
  change klDiv ((ν.prod P).map Prod.swap) ((ν.prod Q).map Prod.swap) = _
  rw [Measure.prod_swap,Measure.prod_swap,← Measure.compProd_const,← Measure.compProd_const]
  exact klDiv_compProd_left _ _ _

lemma keep_law (ν : Measure Ξ) [IsProbabilityMeasure ν] (hb : Measurable b) :
    (ν.prod μ).map (observation b) = ν.prod (μ.map b) := by
  have he := Measure.map_prod_map ν μ measurable_id hb
  rw [Measure.map_id] at he
  exact he.symm

lemma second_law (ν : Measure Ξ) [IsProbabilityMeasure ν] (hw : Measurable w) :
    (ν.prod μ).map (w ∘ Prod.snd) = μ.map w := by
  rw [← Measure.map_map hw measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]

theorem reference_information (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hb : Measurable b) (hw : Measurable w) :
    klDiv ((ν.prod μ).map (fun x ↦ (observation b x,w x.2)))
      (((ν.prod μ).map (observation b)).prod ((ν.prod μ).map (w ∘ Prod.snd))) =
    klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hb.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hb.prodMk hw).aemeasurable
  let D := MeasurableEquiv.prodAssoc (α := Ξ) (β := B) (γ := W)
  have hm : Measurable (fun x : Ξ × Ω ↦ (observation b x,w x.2)) :=
    (observed hb).prodMk (hw.comp measurable_snd)
  rw [keep_law ν hb,second_law ν hw,← embed_kl D.measurableEmbedding,
    Measure.map_map D.measurable hm]
  change klDiv ((ν.prod μ).map (observation (fun x ↦ (b x,w x))))
    (((ν.prod (μ.map b)).prod (μ.map w)).map MeasurableEquiv.prodAssoc) = _
  rw [Measure.prodAssoc_prod,keep_law ν (hb.prodMk hw)]
  exact independent_kl ν _ _

end ExchangeRef

section Parameters

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq C]

/-- Record the fresh reference together with the cell. -/
def marked (r : Ξ × Ω → C) (x : Ξ × Ω) := (x.1,r x)

omit [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq C] in
lemma marked_m (hr : Measurable r) : Measurable (marked r) := measurable_fst.prodMk hr

def covers (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ξ × Ω → C) (w : Ω → W) (K β : ℝ≥0∞) :=
  {x : (Ξ × C) × W | (x.1.2,x.2) ∈ wins μ (fun y ↦ r (x.1.1,y)) w K β}

lemma covers_m (hr : Measurable r) : MeasurableSet (covers μ r w K β) := by
  let D := {z : ((Ξ × C) × W) × Ω | r (z.1.1.1,z.2) = z.1.1.2}
  have hd : MeasurableSet D := measurableSet_eq_fun
    (hr.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
  have h := Kernel.measurable_kernel_prodMk_left
    (κ := (posterior μ w id).comap (Prod.snd : (Ξ × C) × W → W) measurable_snd) hd
  have h' := Kernel.measurable_kernel_prodMk_left (κ := Kernel.const ((Ξ × C) × W) μ) hd
  simp only [Kernel.const_apply] at h'
  exact (measurableSet_le h' measurable_const).inter (measurableSet_le measurable_const
    (measurable_const.mul h))

variable [StandardBorelSpace W] [Nonempty W]

theorem reference_prior (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hr : Measurable r) (hw : Measurable w) (K β : ℝ≥0∞) :
    (((ν.prod μ).map (marked r)).prod (μ.map w)) (covers μ r w K β) ≤ K * β := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hw.aemeasurable
  have hm : MeasurableSet (covers μ r w K β) := covers_m hr
  let R := fun z ↦ μ.map w (Prod.mk z ⁻¹' covers μ r w K β)
  have hR : Measurable R := measurable_measure_prodMk_left hm
  rw [Measure.prod_apply hm,lintegral_map hR (marked_m hr),
    lintegral_prod (fun a ↦ R (marked r a)) (hR.comp (marked_m hr)).aemeasurable]
  refine (lintegral_mono (g := fun _ ↦ K * β) ?_).trans_eq (by simp)
  intro z
  have hz : Measurable (fun x ↦ r (z,x)) := hr.comp (measurable_const.prodMk measurable_id)
  have h := independent_wins (μ := μ) hz hw K β
  have hA : MeasurableSet (wins μ (fun x ↦ r (z,x)) w K β) := wins_m hz
  rw [Measure.prod_apply hA,lintegral_map (measurable_measure_prodMk_left hA) hz] at h
  exact h

end Parameters

section ReferenceFailure

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

variable [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq C] [StandardBorelSpace W]

theorem reference_failure (hr : Measurable r) (hw : Measurable w)
    (hs : MeasurableSet S) (H : ∀ᵐ z ∂ν,
      Cells μ (fun x ↦ r (z,x)) w (Prod.mk z ⁻¹' S) l β)
    (K : ℝ≥0∞) (hf : l * K⁻¹ ≠ ⊤) :
    ((ν.prod μ).map (fun x ↦ (marked r x,w x.2))).real (covers μ r w K β)ᶜ ≤
      (ν.prod μ).real Sᶜ + (l * K⁻¹).toReal := by
  have hm : MeasurableSet (covers μ r w K β) := covers_m hr
  have hg : Measurable (fun x ↦ (marked r x,w x.2)) :=
    (marked_m hr).prodMk (hw.comp measurable_snd)
  rw [measureReal_def,measureReal_def,← ENNReal.toReal_add (measure_ne_top _ _) hf]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hf⟩)
  rw [Measure.map_apply hg hm.compl,Measure.prod_apply (hg hm.compl),Measure.prod_apply hs.compl]
  have he : (∫⁻ z, μ (Prod.mk z ⁻¹' Sᶜ) + l * K⁻¹ ∂ν) =
      (∫⁻ z, μ (Prod.mk z ⁻¹' Sᶜ) ∂ν) + l * K⁻¹ := by
    rw [lintegral_add_left (measurable_measure_prodMk_left hs.compl)]
    simp
  rw [← he]
  apply lintegral_mono_ae
  filter_upwards [H] with z hz
  have hm' : Measurable (fun x ↦ r (z,x)) := hr.comp (measurable_const.prodMk measurable_id)
  have hx := hz.failure hm' hw K hf
  rw [measureReal_def,Measure.map_apply (hm'.prodMk hw) (wins_m hm').compl,
    measureReal_def,← ENNReal.toReal_add (measure_ne_top _ _) hf] at hx
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hf⟩)).mp hx

end ReferenceFailure

section ReferenceCost

open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked LocalTest.Masked.FirstCut LocalTest.Masked.CutRecovery
variable {Ξ Ω B C W : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace W] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {b : Ω → B} {w : Ω → W}
    {r : Ξ × Ω → C} {f : Ξ × B → C} {S : Set (Ξ × Ω)} {K β l : ℝ≥0∞}

variable [StandardBorelSpace Ξ] [Nonempty Ξ]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace C] {s η t : ℝ} {n : ℕ}

def remaining (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b : Ω → B) (w : Ω → W) (f : Ξ × B → C) :=
  excess (ν.prod μ) (marked (f ∘ observation b)) (w ∘ Prod.snd) (b ∘ Prod.snd)

theorem report_remainder (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hb : Measurable b) (hw : Measurable w) (hf : Measurable f) :
    remaining ν μ b w f =
      excess (ν.prod μ) (marked (f ∘ observation b)) (w ∘ Prod.snd) (observation b) := by
  haveI : Nonempty C := ⟨f (Classical.arbitrary _)⟩
  have hg := marked_m (hf.comp (observed hb))
  apply le_antisymm
  · exact post_cost hg (hw.comp measurable_snd) (observed hb) (hb.comp measurable_snd)
      (measurable_snd.comp measurable_snd) (ae_of_all _ (fun _ ↦ rfl))
  exact post_cost hg (hw.comp measurable_snd) (hb.comp measurable_snd) (observed hb)
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (ae_of_all _ (fun _ ↦ rfl))

theorem reference_split (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (hb : Measurable b) (hw : Measurable w) (hf : Measurable f) :
    klDiv ((ν.prod μ).map (fun x ↦ (marked (f ∘ observation b) x,w x.2)))
      (((ν.prod μ).map (marked (f ∘ observation b))).prod (μ.map w)) + remaining ν μ b w f =
    klDiv (μ.map (fun x ↦ (b x,w x))) ((μ.map b).prod (μ.map w)) := by
  rw [report_remainder ν hb hw hf,← reference_information ν hb hw]
  have h := report_split (μ := ν.prod μ) (observed hb) (hw.comp measurable_snd) (marked_m hf)
  rw [second_law ν hw] at h
  rw [second_law ν hw]
  exact h.symm

end ReferenceCost

end Likelihood
end
