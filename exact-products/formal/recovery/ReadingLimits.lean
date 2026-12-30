import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! ### DecoderGap -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Conditioning on a smaller record and then changing its coordinates. -/
theorem change_record (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel Y Z) [IsMarkovKernel κ]
    {f : X → Y} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (fun a ↦ (f a.1, a.2)) = μ.map f ⊗ₘ κ := by
  have hm : Measurable (fun a : X × Z ↦ (f a.1, a.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- A possibly dependent fine observation Z over the record X. The reference measure
uses an arbitrary base law and an explicitly specified prediction kernel. -/
theorem observation_gap [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z)) (ν : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (κ : Kernel X Z) [IsMarkovKernel κ] :
    klDiv ρ (ν ⊗ₘ κ) = klDiv ρ.fst ν + klDiv ρ (ρ.fst ⊗ₘ κ) := by
  simpa only [Measure.disintegrate ρ ρ.condKernel] using
    klDiv_compProd_eq_add ρ.fst ν ρ.condKernel κ

/-- Equality in the projection inequality. Finiteness is imposed only on the coarse term. -/
theorem exact_replacement [StandardBorelSpace Z] [Nonempty Z]
    (ρ : Measure (X × Z)) (ν : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (κ : Kernel X Z) [IsMarkovKernel κ] (hfin : klDiv ρ.fst ν ≠ ∞) :
    klDiv ρ (ν ⊗ₘ κ) = klDiv ρ.fst ν ↔ ρ = ρ.fst ⊗ₘ κ := by
  rw [observation_gap, ← klDiv_eq_zero_iff, ← ENNReal.add_right_inj (b := klDiv ρ (ρ.fst ⊗ₘ κ)) (c := 0) hfin, add_zero]

theorem graph_replacement [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → Z} (hg : Measurable g)
    (κ : Kernel X Z) [IsMarkovKernel κ]
    (h : μ.map (fun x ↦ (x, g x)) = μ ⊗ₘ κ) :
    ∀ᵐ x ∂μ, κ x = Measure.dirac (g x) := by
  have he : μ ⊗ₘ Kernel.deterministic g hg = μ ⊗ₘ κ :=
    (Measure.compProd_deterministic hg).trans h
  have hk := condKernel_compProd μ (Kernel.deterministic g hg)
  simp only [he] at hk
  exact (condKernel_compProd μ κ).symm.trans hk

end FlagRecovery.Decoder
end

/-! ### DecoderRead -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z]

/-- A measurable left inverse of the map which assigns to a point its Dirac law.
The value at non-Dirac measures need not have any special property. -/
theorem read_dirac (κ : Kernel Y Z) :
    ∃ d : Y → Z, Measurable d ∧ ∀ y z, κ y = Measure.dirac z → d y = z := by
  let e := measurableEmbedding_embeddingReal Z
  have hf : Measurable fun y ↦ ∫ z, embeddingReal Z z ∂κ y :=
    e.measurable.stronglyMeasurable.integral_kernel.measurable
  refine ⟨_, e.measurable_invFun.comp hf, ?_⟩
  intro y z hz
  change e.invFun (∫ v, embeddingReal Z v ∂κ y) = z
  rw [hz, integral_dirac]
  exact e.leftInverse_invFun z

/-- A deterministic output can be recovered from a visible input if its conditional
law does not need the rest of the input. -/
theorem read_graph {μ : Measure X} [IsFiniteMeasure μ] {g : X → Z} (hg : Measurable g)
    {v : X → Y} (hv : Measurable v) (κ : Kernel Y Z) [IsMarkovKernel κ]
    (h : μ.map (fun x ↦ (x, g x)) = μ ⊗ₘ κ.comap v hv) :
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ x ∂μ, d (v x) = g x := by
  obtain ⟨d, hd, hdc⟩ := read_dirac κ
  refine ⟨d, hd, ?_⟩
  filter_upwards [graph_replacement hg (κ.comap v hv) h] with x hx
  exact hdc _ _ hx

/-- The converse. A recovered output has the correct law even after adjoining the
whole random input, as long as the prediction only uses its visible record. -/
theorem recovered_graph {μ : Measure X} [IsFiniteMeasure μ] {g : X → Z} (hg : Measurable g)
    {v : X → Y} (hv : Measurable v) {d : Y → Z} (hd : Measurable d)
    (h : ∀ᵐ x ∂μ, d (v x) = g x) :
    μ.map (fun x ↦ (x, g x)) =
      μ ⊗ₘ (μ.map (fun x ↦ (v x, g x))).condKernel.comap v hv := by
  let ρ := μ.map (fun x ↦ (v x, g x))
  have hρ : ρ = μ.map v ⊗ₘ Kernel.deterministic d hd := by
    rw [Measure.compProd_deterministic hd, Measure.map_map (show Measurable (fun y ↦ (y, d y)) by fun_prop) hv]
    apply Measure.map_congr
    filter_upwards [h] with x hx
    exact Prod.ext rfl hx.symm
  have hk : ρ.condKernel =ᵐ[μ.map v] Kernel.deterministic d hd := by
    simp only [hρ]
    exact condKernel_compProd _ _
  rw [← Measure.compProd_deterministic hg]
  apply Measure.compProd_congr
  filter_upwards [h, ae_of_ae_map hv.aemeasurable hk] with x hx hκ
  change Measure.dirac (g x) = ρ.condKernel (v x)
  rw [hκ]
  exact congrArg Measure.dirac hx.symm

end FlagRecovery.Decoder
end

/-! ### DecoderRecords -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Y A Z : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace Z]

/-- The first n letters. Dropping the last components has no ordering convention
for the underlying action. -/
def takeWord (n : ℕ) (w : ℕ → A) : Fin n → A := fun j ↦ w j.val

@[fun_prop] lemma measurable_takeWord (n : ℕ) :
    Measurable (takeWord (A := A) n) :=
  measurable_pi_lambda _ fun j ↦ measurable_pi_apply j.val

theorem ext_tape {μ ν : Measure (ℕ → A)} [IsFiniteMeasure μ]
    (h : ∀ m : ℕ, ∃ n ≥ m, μ.map (takeWord n) = ν.map (takeWord n)) :
    μ = ν := by
  let P (I : Finset ℕ) := μ.map (I.restrict (π := fun _ ↦ A))
  haveI : ∀ I, IsFiniteMeasure (P I) := fun I ↦ by unfold P; infer_instance
  have hm : IsProjectiveLimit (α := fun _ : ℕ ↦ A) μ P := fun _ ↦ rfl
  apply hm.unique
  intro I
  obtain ⟨b, hb⟩ := I.finite_toSet.bddAbove
  obtain ⟨n, hn, he⟩ := h (b + 1)
  let i : I → Fin n := fun k ↦ ⟨k.val, lt_of_le_of_lt (hb k.property) hn⟩
  let f : (Fin n → A) → (I → A) := fun w k ↦ w (i k)
  have hf : Measurable f := measurable_pi_lambda _ fun k ↦ measurable_pi_apply (i k)
  have he' := congrArg (Measure.map f) he.symm
  rw [Measure.map_map hf (measurable_takeWord n), Measure.map_map hf (measurable_takeWord n)] at he'
  exact he'

/-- Uniqueness of the joint law, retaining both a visible record and the question
asked of the whole sequence. -/
theorem ext_records {μ ν : Measure ((Y × (ℕ → A)) × Z)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ m : ℕ, ∃ n ≥ m, μ.map (fun p ↦ ((p.1.1, takeWord n p.1.2), p.2)) =
      ν.map (fun p ↦ ((p.1.1, takeWord n p.1.2), p.2))) : μ = ν := by
  apply Measure.ext_prod
  intro s t hs ht
  let cut (ρ : Measure ((Y × (ℕ → A)) × Z)) := (ρ.restrict (Prod.snd ⁻¹' t)).fst
  have cut_apply (ρ : Measure ((Y × (ℕ → A)) × Z)) {B} (hB : MeasurableSet B) :
      cut ρ B = ρ (B ×ˢ t) := by
    rw [show cut ρ = (ρ.restrict (Prod.snd ⁻¹' t)).map Prod.fst from rfl,
      Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB)]
    rfl
  suffices cut μ = cut ν by rw [← cut_apply μ hs, ← cut_apply ν hs, this]
  haveI : IsFiniteMeasure (cut μ) := by unfold cut; infer_instance
  apply Measure.ext_prod
  intro u v hu hv
  let onU (ρ : Measure (Y × (ℕ → A))) := (ρ.restrict (Prod.fst ⁻¹' u)).snd
  have onU_apply (ρ : Measure (Y × (ℕ → A))) {B} (hB : MeasurableSet B) :
      onU ρ B = ρ (u ×ˢ B) := by
    rw [show onU ρ = (ρ.restrict (Prod.fst ⁻¹' u)).map Prod.snd from rfl,
      Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB),
      inter_comm]
    rfl
  suffices onU (cut μ) = onU (cut ν) by
    rw [← onU_apply (cut μ) hv, ← onU_apply (cut ν) hv, this]
  haveI : IsFiniteMeasure (onU (cut μ)) := by unfold onU; infer_instance
  apply ext_tape
  intro m
  obtain ⟨n, hn, he⟩ := h m
  refine ⟨n, hn, ?_⟩
  have hf : Measurable (fun p : (Y × (ℕ → A)) × Z ↦
      ((p.1.1, takeWord n p.1.2), p.2)) := by fun_prop
  ext B hB
  have key := congrArg (fun ρ : Measure ((Y × (Fin n → A)) × Z) ↦ ρ ((u ×ˢ B) ×ˢ t)) he
  simp only [Measure.map_apply hf ((hu.prod hB).prod ht)] at key
  rw [Measure.map_apply (measurable_takeWord _) hB,
    Measure.map_apply (measurable_takeWord _) hB,
    onU_apply _ (measurable_takeWord n hB), onU_apply _ (measurable_takeWord n hB),
    cut_apply _ (hu.prod <| measurable_takeWord n hB),
    cut_apply _ (hu.prod <| measurable_takeWord n hB)]
  exact key

end FlagRecovery.Decoder
end

/-! ### DecoderInformation -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]

/-- Independent samples with the two observation coordinates kept together in law.
We put the tested input next to the visible coordinate for the chain rule. -/
def separate (α : Measure X) (π : Measure (Y × Z)) :
    Measure ((Y × X) × Z) :=
  (α.prod π).map fun p ↦ ((p.2.1, p.1), p.2.2)

theorem separate_kernel (α : Measure X) [IsFiniteMeasure α]
    (β : Measure Y) [IsFiniteMeasure β] (κ : Kernel Y Z) [IsMarkovKernel κ] :
    separate α (β ⊗ₘ κ) = β.prod α ⊗ₘ κ.comap Prod.fst measurable_fst := by
  have hh : Measurable (fun p : X × (Y × Z) ↦ ((p.2.1, p.1), p.2.2)) := by fun_prop
  ext s hs
  rw [separate, Measure.map_apply hh hs, Measure.prod_apply (hh hs),
    Measure.compProd_apply hs, lintegral_prod_symm _
      (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.compProd_apply (measurable_prodMk_left (hh hs))]
  rfl

/-- Mutual information of a tested input and a visible observation. -/
def info (μ : Measure Ω) (v : Ω → Y) (w : Ω → X) : ℝ≥0∞ :=
  klDiv (μ.map fun a ↦ (v a, w a)) ((μ.map v).prod (μ.map w))

/-- Mutual information with a refined observation. The second measure is the product of
the same two marginals as in the usual definition, with the same coordinate order. -/
def refined (μ : Measure Ω) (v : Ω → Y) (g : Ω → Z) (w : Ω → X) : ℝ≥0∞ :=
  klDiv (μ.map fun a ↦ ((v a, w a), g a))
    (separate (μ.map w) (μ.map fun a ↦ (v a, g a)))

variable [StandardBorelSpace Z] [Nonempty Z]
  {μ : Measure Ω} [IsFiniteMeasure μ] {v : Ω → Y} {g : Ω → Z} {w : Ω → X}

theorem separate_disintegrate (hg : Measurable g) :
    separate (μ.map w) (μ.map fun a ↦ (v a, g a)) =
      (μ.map v).prod (μ.map w) ⊗ₘ
        (μ.map fun a ↦ (v a, g a)).condKernel.comap Prod.fst measurable_fst := by
  let π := μ.map fun a ↦ (v a, g a)
  have h := separate_kernel (μ.map w) π.fst π.condKernel
  rw [Measure.disintegrate π π.condKernel] at h
  have hp : π.fst = μ.map v := Measure.fst_map_prodMk hg
  rw [hp] at h
  exact h

/-- The two informations agree exactly when one can resample the fine output given
the visible output alone without changing its joint law with the tested variable. -/
theorem same_info (hg : Measurable g) (hfin : info μ v w ≠ ∞) :
    refined μ v g w = info μ v w ↔
    (μ.map fun a ↦ ((v a, w a), g a)) = (μ.map fun a ↦ (v a, w a)) ⊗ₘ
      (μ.map fun a ↦ (v a, g a)).condKernel.comap Prod.fst measurable_fst := by
  unfold refined info
  rw [separate_disintegrate hg]
  have hr := exact_replacement (μ.map fun a ↦ ((v a, w a), g a))
    ((μ.map v).prod (μ.map w))
    ((μ.map fun a ↦ (v a, g a)).condKernel.comap Prod.fst measurable_fst)
    (by rw [Measure.fst_map_prodMk hg]; exact hfin)
  rw [Measure.fst_map_prodMk hg] at hr
  exact hr

end FlagRecovery.Decoder
end

/-! ### DecoderLimits -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → Y} {g : Ω → Z} {w : Ω → X} {a : Ω → ℕ → A}

/-- Changing the test variable does not change the predictor. -/
theorem push_prediction (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    (κ : Kernel Y Z) [IsMarkovKernel κ] {X' : Type*} [MeasurableSpace X']
    {f : X → X'} (hf : Measurable f)
    (h : (μ.map fun u ↦ ((v u, w u), g u)) =
      (μ.map fun u ↦ (v u, w u)) ⊗ₘ κ.comap Prod.fst measurable_fst) :
    (μ.map fun u ↦ ((v u, f (w u)), g u)) =
      (μ.map fun u ↦ (v u, f (w u))) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  let r := fun p : Y × X ↦ (p.1, f p.2)
  have hr : Measurable r := by unfold r; fun_prop
  have he := change_record (μ.map fun u ↦ (v u, w u))
    (κ.comap (Prod.fst : Y × X' → Y) measurable_fst) hr
  have hκ : (κ.comap (Prod.fst : Y × X' → Y) measurable_fst).comap r hr =
      κ.comap (Prod.fst : Y × X → Y) measurable_fst := rfl
  rw [hκ, ← h, Measure.map_map (by fun_prop) ((hv.prodMk hw).prodMk hg),
    Measure.map_map hr (hv.prodMk hw)] at he
  exact he

/-- Sufficient observations retain exactly the same information about any tested input. -/
theorem info_of_decoder [StandardBorelSpace Z] [Nonempty Z]
    (hv : Measurable v) (hw : Measurable w) (hg : Measurable g)
    {d : Y → Z} (hd : Measurable d) (he : ∀ᵐ u ∂μ, d (v u) = g u) :
    refined μ v g w = info μ v w := by
  have h := recovered_graph hg hv hd he
  let κ := (μ.map fun u ↦ (v u, g u)).condKernel
  have hm := change_record μ (κ.comap (Prod.fst : Y × X → Y) measurable_fst) (hv.prodMk hw)
  have hκ : (κ.comap (Prod.fst : Y × X → Y) measurable_fst).comap _
      (hv.prodMk hw) = κ.comap v hv := rfl
  rw [hκ, ← h, Measure.map_map (by fun_prop)
    (show Measurable (fun u ↦ (u, g u)) by fun_prop)] at hm
  have law : (μ.map fun u ↦ ((v u, w u), g u)) =
      (μ.map fun u ↦ (v u, w u)) ⊗ₘ κ.comap Prod.fst measurable_fst := hm
  unfold refined info
  rw [law, separate_disintegrate hg]
  exact klDiv_compProd_left _ _ _

/-- Resampling from a coarse record at an unbounded sequence of prefix lengths
gives resampling on the entire input sequence. -/
theorem limit_prediction (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (κ : Kernel Y Z) [IsMarkovKernel κ]
    (h : ∀ m : ℕ, ∃ n ≥ m, (μ.map fun u ↦ ((v u, takeWord n (a u)), g u)) =
      (μ.map fun u ↦ (v u, takeWord n (a u))) ⊗ₘ κ.comap Prod.fst measurable_fst) :
    (μ.map fun u ↦ ((v u, a u), g u)) =
      (μ.map fun u ↦ (v u, a u)) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  apply ext_records
  intro m
  obtain ⟨n, hn, he⟩ := h m
  refine ⟨n, hn, ?_⟩
  let r := fun p : Y × (ℕ → A) ↦ (p.1, takeWord n p.2)
  have hr : Measurable r := by unfold r; fun_prop
  have hm := change_record (μ.map fun u ↦ (v u, a u))
    (κ.comap (Prod.fst : Y × (Fin n → A) → Y) measurable_fst) hr
  rw [Measure.map_map hr (hv.prodMk ha)] at hm
  rw [Measure.map_map (by fun_prop) ((hv.prodMk ha).prodMk hg)]
  exact he.trans hm.symm

end FlagRecovery.Decoder
end

/-! ### DecoderFactor -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {v : Ω → Y} {g : Ω → Z} {a : Ω → ℕ → A}

/-- The infinite-sequence decoding step, including the assumption that the unknown
is already determined by the visible record and the full input sequence. -/
theorem decode_prediction (hv : Measurable v) (ha : Measurable a)
    (κ : Kernel Y Z) [IsMarkovKernel κ]
    (h : (μ.map fun u ↦ ((v u, a u), g u)) =
      (μ.map fun u ↦ (v u, a u)) ⊗ₘ κ.comap Prod.fst measurable_fst)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ u ∂μ, G (v u, a u) = g u) :
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ u ∂μ, d (v u) = g u := by
  obtain ⟨G, hG, he⟩ := hc
  have hm := hv.prodMk ha
  have hg : (μ.map fun u ↦ (v u, a u)).map (fun x ↦ (x, G x)) =
      (μ.map fun u ↦ (v u, a u)) ⊗ₘ κ.comap Prod.fst measurable_fst := by
    rw [← h, Measure.map_map (show Measurable (fun x ↦ (x, G x)) by fun_prop) hm]
    apply Measure.map_congr
    filter_upwards [he] with u hu
    exact Prod.ext rfl hu
  obtain ⟨d, hd, hdec⟩ := read_graph hG measurable_fst κ hg
  refine ⟨d, hd, ?_⟩
  filter_upwards [ae_of_ae_map hm.aemeasurable hdec, he] with u hu hu'
  exact hu.trans hu'

/-- Sufficiency for the whole code follows from equality in the information comparison
at arbitrarily large prefix lengths. No independence or stationarity is needed. -/
theorem decode (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ u ∂μ, G (v u, a u) = g u)
    (h : ∀ m : ℕ, ∃ n ≥ m, info μ v (takeWord n ∘ a) ≠ ∞ ∧
      refined μ v g (takeWord n ∘ a) = info μ v (takeWord n ∘ a)) :
    ∃ d : Y → Z, Measurable d ∧ ∀ᵐ u ∂μ, d (v u) = g u := by
  let κ := (μ.map fun u ↦ (v u, g u)).condKernel
  refine decode_prediction hv ha κ (limit_prediction hv ha hg κ ?_) hc
  intro m
  obtain ⟨n, hn, hf, he⟩ := h m
  exact ⟨n, hn, (same_info hg hf).mp he⟩

/-- For finite coarse informations, a measurable decoder is equivalent to equality
for every finite observation of the input tape, and in fact for every Borel test. -/
theorem decoder_iff (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    (hc : ∃ G : Y × (ℕ → A) → Z, Measurable G ∧ ∀ᵐ u ∂μ, G (v u, a u) = g u)
    (hf : ∀ n : ℕ, info μ v (takeWord n ∘ a) ≠ ∞) :
    (∃ d : Y → Z, Measurable d ∧ ∀ᵐ u ∂μ, d (v u) = g u) ↔
      ∀ n : ℕ, refined μ v g (takeWord n ∘ a) = info μ v (takeWord n ∘ a) := by
  constructor
  · rintro ⟨d, hd, he⟩ n
    exact info_of_decoder hv ((measurable_takeWord n).comp ha) hg hd he
  · exact fun h ↦ decode hv ha hg hc fun m ↦ ⟨m, le_rfl, hf m, h m⟩

omit [StandardBorelSpace Z] [Nonempty Z] in
/-- Removing an independent reference. This is used only when the visible and hidden
records have versions independent of the reference, jointly. -/
theorem remove_seed {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν]
    {d : S × Y → Z} (hd : Measurable d)
    (h : ∀ᵐ x ∂ν.prod μ, d (x.1, v x.2) = g x.2) :
    ∃ D : Y → Z, Measurable D ∧ ∀ᵐ u ∂μ, D (v u) = g u := by
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨fun y ↦ d (s, y), hd.comp measurable_prodMk_left, hs⟩

end FlagRecovery.Decoder
end
