import CostComparison
import PosteriorUpdates
import RelativeDecoding
import WordRates

/-! ### PairMixed -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : Kernel X Z} [IsMarkovKernel P] {Q : Kernel Y Z} [IsMarkovKernel Q]
    {v : X → Y} {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

def liftCost (v : X → Y) (c : Y × (Z × Z) → ℝ≥0∞) (p : X × (Z × Z)) := c (v p.1, p.2)

@[fun_prop] lemma measurable_liftCost (hv : Measurable v) (hc : Measurable c) :
    Measurable (liftCost v c) := hc.comp ((hv.comp measurable_fst).prodMk measurable_snd)

theorem mixed (hv : Measurable v) (hc : Measurable c)
    (h : (μ ⊗ₘ P).map (fun p ↦ (v p.1, p.2)) = ν ⊗ₘ Q) :
    compare μ P (Q.comap v hv) (liftCost v c) = compare ν Q Q c ∧
    compare μ (Q.comap v hv) P (liftCost v c) = compare ν Q Q c := by
  have test : ∀ F : Y × Z → ℝ≥0∞, Measurable F →
      (∫⁻ x, ∫⁻ t, F (v x,t) ∂P x ∂μ) = ∫⁻ y, ∫⁻ t, F (y,t) ∂Q y ∂ν := by
    intro F hF
    have hm : Measurable (fun p : X × Z ↦ (v p.1, p.2)) := by fun_prop
    rw [← Measure.lintegral_compProd hF, ← h, lintegral_map hF hm,
      Measure.lintegral_compProd (show Measurable (fun p ↦ F (v p.1, p.2)) by fun_prop)]
  let L : Kernel (Y × Z) Z := Q.comap Prod.fst measurable_fst
  let F := fun p : Y × Z ↦ ∫⁻ t, c (p.1, p.2, t) ∂L p
  let G := fun p : Y × Z ↦ ∫⁻ t, c (p.1, t, p.2) ∂L p
  have hF : Measurable F := Measurable.lintegral_kernel_prod_right
    (κ := L) (f := fun p t ↦ c (p.1, p.2, t)) (by unfold Function.uncurry; fun_prop)
  have hG : Measurable G := Measurable.lintegral_kernel_prod_right
    (κ := L) (f := fun p t ↦ c (p.1, t, p.2)) (by unfold Function.uncurry; fun_prop)
  have hu (y : Y) : Measurable (fun z ↦ c (y,z)) := hc.comp measurable_prodMk_left
  constructor
  · refine Eq.trans ?_ ((test F hF).trans ?_)
    · exact lintegral_congr fun x ↦ lintegral_prod _ (hu (v x)).aemeasurable
    · exact lintegral_congr fun y ↦ (lintegral_prod (μ := Q y) (ν := Q y) _ (hu y).aemeasurable).symm
  · refine Eq.trans ?_ ((test G hG).trans ?_)
    · exact lintegral_congr fun x ↦ lintegral_prod_symm _ (hu (v x)).aemeasurable
    · exact lintegral_congr fun y ↦ (lintegral_prod_symm (μ := Q y) (ν := Q y) _ (hu y).aemeasurable).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
lemma unchanged (hv : Measurable v) (hc : Measurable c) (h : μ.map v = ν) :
    compare μ (Q.comap v hv) (Q.comap v hv) (liftCost v c) = compare ν Q Q c := by
  rw [← h]
  exact (lintegral_map (measurable_atCost (P := Q) (Q := Q) hc) hv).symm

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairChange -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : Kernel X Z} [IsMarkovKernel P] {Q : Kernel Y Z} [IsMarkovKernel Q]
    {v : X → Y} {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

omit [IsProbabilityMeasure ν] in
lemma compare_add {d : Y × (Z × Z) → ℝ≥0∞} (hc : Measurable c) :
    compare ν Q Q (fun z ↦ c z + d z) = compare ν Q Q c + compare ν Q Q d := by
  unfold compare
  rw [← lintegral_add_left (measurable_atCost hc)]
  apply lintegral_congr
  intro y
  exact lintegral_add_left (show Measurable (fun z ↦ c (y,z)) from
    hc.comp measurable_prodMk_left) (fun z ↦ d (y,z))

lemma compare_const :
    compare ν Q Q (fun _ ↦ M) = M := by
  simp [compare, atCost, cross]

lemma compare_complement {d : Y × (Z × Z) → ℝ≥0∞} (hc : Measurable c)
    (h : ∀ u, c u + d u = M) :
    compare ν Q Q c + compare ν Q Q d = M := by
  rw [← compare_add hc, show (fun u ↦ c u + d u) = (fun _ ↦ M) from funext h,
    compare_const]

variable [MeasurableSpace.CountableOrCountablyGenerated X Z]

lemma change_upper (hv : Measurable v) (hc : Measurable c) (hl : ∀ z, c z ≤ M)
    (hM : M ≠ ∞) (hp : μ.map v = ν)
    (h : (μ ⊗ₘ P).map (fun p ↦ (v p.1, p.2)) = ν ⊗ₘ Q) :
    compare ν Q Q c ≤ compare μ P P (liftCost v c) +
      M * klDiv (μ ⊗ₘ P) (μ ⊗ₘ Q.comap v hv) := by
  obtain ⟨hlm, hrm⟩ := mixed hv hc h
  have hb := conditional_bound μ P (Q.comap v hv) (measurable_liftCost hv hc)
    (fun z ↦ hl (v z.1, z.2)) hM
  rw [hlm, hrm, unchanged hv hc hp, add_assoc] at hb
  exact ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top hM (compare_le ν Q Q hl)) hb

theorem change_lower (hv : Measurable v) (hc : Measurable c) (hl : ∀ z, c z ≤ M)
    (hM : M ≠ ∞) (hp : μ.map v = ν)
    (h : (μ ⊗ₘ P).map (fun p ↦ (v p.1, p.2)) = ν ⊗ₘ Q) :
    compare μ P P (liftCost v c) ≤ compare ν Q Q c +
      M * klDiv (μ ⊗ₘ P) (μ ⊗ₘ Q.comap v hv) := by
  let d := fun z ↦ M - c z
  have hd : Measurable d := measurable_const.sub hc
  have he (u) : c u + d u = M := add_tsub_cancel_of_le (hl u)
  have hb := change_upper hv hd (fun _ ↦ (show _ ≤ M from tsub_le_self)) hM hp h
  have hq := compare_complement (ν := ν) (Q := Q) hc he
  have hf := compare_complement (ν := μ) (Q := P) (d := liftCost v d)
    (measurable_liftCost hv hc) (fun z ↦ he (v z.1,z.2))
  apply ENNReal.le_of_add_le_add_left (a := compare μ P P (liftCost v d))
    (ne_top_of_le_ne_top hM (compare_le μ P P (fun _ ↦ tsub_le_self)))
  rw [add_comm, hf, add_left_comm]
  refine hq.symm.le.trans ?_
  exact add_le_add le_rfl hb

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairDispersion -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

/-- Expected cost of two independent draws of the target from the same posterior. -/
def dispersion (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y) (g : Ω → Z)
    (c : Y × (Z × Z) → ℝ≥0∞) :=
  compare (μ.map v) (posterior μ v g) (posterior μ v g) c

/-- Conditional information of a test a and target g given v. -/
def excess (μ : Measure Ω) [IsFiniteMeasure μ] (v : Ω → Y) (a : Ω → A) (g : Ω → Z) :=
  klDiv (μ.map fun x ↦ ((v x, a x), g x))
    ((μ.map fun x ↦ (v x, a x)) ⊗ₘ (posterior μ v g).comap Prod.fst measurable_fst)

theorem excess_gap (hg : Measurable g) (η : Kernel Y A) [IsMarkovKernel η] :
    refinedGiven μ v g a η = given μ v a η + excess μ v a g :=
  given_gap hg η

lemma dispersion_le (hv : Measurable v) (hl : ∀ z, c z ≤ M) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (g : Ω → Z) : dispersion μ v g c ≤ M := by
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  exact compare_le _ _ _ hl

theorem resample (μ : Measure Ω) [IsProbabilityMeasure μ] (hv : Measurable v)
    (ha : Measurable a) (hg : Measurable g) (hc : Measurable c) (hl : ∀ z, c z ≤ M)
    (hM : M ≠ ∞) :
    let D := dispersion μ v g c
    let D' := dispersion μ (fun x ↦ (v x,a x)) g (liftCost Prod.fst c)
    D ≤ D' + M * excess μ v a g ∧ D' ≤ D + M * excess μ v a g := by
  let w := fun x ↦ (v x, a x)
  have hw : Measurable w := hv.prodMk ha
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  haveI := Measure.isProbabilityMeasure_map hw.aemeasurable (μ := μ)
  have hp : (μ.map w).map Prod.fst = μ.map v := Measure.fst_map_prodMk ha
  have h : (μ.map w ⊗ₘ posterior μ w g).map (fun p ↦ (p.1.1, p.2)) =
      μ.map v ⊗ₘ posterior μ v g := by
    rw [← joint_posterior hg, ← joint_posterior hg,
      Measure.map_map (by fun_prop) (hw.prodMk hg)]
    rfl
  have h1 := change_upper measurable_fst hc hl hM hp h
  have h2 := change_lower measurable_fst hc hl hM hp h
  rw [← joint_posterior hg] at h1 h2
  exact ⟨h1, h2⟩

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairUpdate -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

variable {T : Ω → Ω} {H : (Y × A) × Z → Z}

/-- A carried pair always uses the same letter, even for random auxiliary states. -/
lemma pair_update (D : Record μ v T a) (hg : Measurable g) (hH : Measurable H)
    (he : ∀ᵐ x ∂μ, H ((v (T x), a x), g (T x)) = g x) :
    ∀ᵐ x ∂μ, posterior μ (fun x ↦ (v x,a x)) g (v x,a x) =
      (posterior μ v g (v (T x))).map (fun z ↦ H ((v (T x), a x), z)) := by
  let w := fun x ↦ (v x,a x)
  have hw : Measurable w := D.observable.prodMk D.letter
  let f := fun p : Y × A ↦ (D.pull p,p.2)
  have hf : Measurable f := D.map_pull.prodMk measurable_snd
  let L : Kernel (Y × A) Z := (posterior μ v g).comap Prod.fst measurable_fst
  have hk : (μ.map fun x ↦ (w x, g (T x))) = μ.map w ⊗ₘ L.comap f hf := by
    have eq : L.comap f hf = (posterior μ v g).comap D.pull D.map_pull := by
      ext r B
      rfl
    rw [eq]
    exact D.next_law hg
  have hu : ∀ᵐ x ∂μ, H (f (w x),g (T x)) = g x := by
    filter_upwards [he, D.backward] with x hx ht
    simp only [f, w, ← ht, hx]
  let R := ((Kernel.id ×ₖ L).map H).comap f hf
  haveI := Kernel.IsMarkovKernel.map (Kernel.id ×ₖ L) hH
  have hs : posterior μ w g =ᵐ[μ.map w] R := by
    have hb : (μ.map fun x ↦ (w x,g x)) = μ.map w ⊗ₘ R :=
      transform_prediction hw (hg.comp D.shift) hf L hk hH hu
    unfold posterior
    simp only [hb]
    exact condKernel_compProd _ _
  filter_upwards [ae_of_ae_map hw.aemeasurable hs, D.backward] with x hx ht
  rw [ht]
  refine hx.trans ?_
  rw [show R (w x) = ((Kernel.id ×ₖ L).map H) (f (w x)) from rfl, transform_sample L hH]
  rfl

end PairCost

end FlagRecovery.Decoder
end
