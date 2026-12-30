import InfiniteObservations
import ConditionalEntropy
import RelativeChannels

/-! ### IncrementAtoms -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

/-- The conditional distribution has positive mass at the realized value.
The statement concerns almost every individual sample. -/
def atomic (μ : Measure X) [IsFiniteMeasure μ] (v : X → Y) (g : X → Z) : Prop :=
  ∀ᵐ x ∂μ, 0 < posterior μ v g (v x) {g x}

lemma atom_of_entropy (hv : Measurable v) (hg : Measurable g)
    (h : entropy μ v g ≠ ∞) : atomic μ v g := by
  have hc := predictive_entropy (μ := μ) hv hg (posterior μ v g) (joint_posterior hg)
  rw [hc] at h
  have ha := (klDiv_ne_top_iff.mp h).1.kernel_of_compProd
  filter_upwards [ae_of_ae_map (hv.prodMk hg).aemeasurable ha] with x hx
  by_contra hn
  have e : posterior μ v g (v x) {g x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
  have he := hx (s := {g x}) e
  simp [Kernel.deterministic_apply] at he

lemma graph_ac (hv : Measurable v) (hg : Measurable g) (h : atomic μ v g) :
    (μ.map fun x ↦ (x,g x)) ≪ μ ⊗ₘ (posterior μ v g).comap v hv := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz ↦ ?_
  rw [Measure.map_apply (show Measurable (fun x ↦ (x,g x)) from measurable_id.prodMk hg) hs, measure_eq_zero_iff_ae_notMem]
  rw [measure_eq_zero_iff_ae_notMem,Measure.ae_compProd_iff hs.compl] at hz
  filter_upwards [h,hz] with x hx hy
  intro hm
  have e : (posterior μ v g).comap v hv x (Prod.mk x ⁻¹' s) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr hy
  have sub : {g x} ⊆ Prod.mk x ⁻¹' s := Set.singleton_subset_iff.mpr hm
  exact hx.not_ge ((measure_mono sub).trans e.le)

end FlagRecovery.Increments
end

/-! ### IncrementForecast -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

variable {c : Z × Z → ℝ≥0∞} {K : Kernel Y Z} [IsMarkovKernel K]


/-- Expected test value for a proposed point and a fresh sample. -/
def forecast (K : Kernel Y Z) (c : Z × Z → ℝ≥0∞) (p : Y × Z) :=
  ∫⁻ t, c (p.2,t) ∂K p.1

omit [StandardBorelSpace Z] [Nonempty Z] in
@[fun_prop] lemma measurable_forecast (hc : Measurable c) :
    Measurable (forecast K c) := by
  let L : Kernel (Y × Z) Z := K.comap Prod.fst measurable_fst
  exact Measurable.lintegral_kernel_prod_right
    (κ := L) (f := fun p t ↦ c (p.2,t)) (by unfold Function.uncurry; fun_prop)

omit [StandardBorelSpace Z] [Nonempty Z] in
lemma forecast_le (hl : ∀ t, c t ≤ 1) (p : Y × Z) :
    forecast K c p ≤ 1 := by
  unfold forecast
  exact (lintegral_mono (fun t ↦ hl (p.2,t))).trans (by simp)

lemma experiment (hv : Measurable v) (hg : Measurable g) (hc : Measurable c) :
    dispersion μ v g (fun t ↦ c t.2) =
      ∫⁻ x, forecast (posterior μ v g) c (v x,g x) ∂μ := by
  have h := measurable_forecast (K := posterior μ v g) hc
  rw [← lintegral_map h (hv.prodMk hg),joint_posterior hg,Measure.lintegral_compProd h]
  unfold dispersion PairCost.compare atCost cross
  exact lintegral_congr fun y ↦ lintegral_prod _ hc.aemeasurable

omit [Nonempty Z] [StandardBorelSpace Z] in
lemma swap_test (K J : Kernel Y Z) [IsMarkovKernel K] [IsMarkovKernel J]
    (hc : Measurable c) {f : Y × Z → ℝ≥0∞} (hf : Measurable f) (y : Y) :
    (∫⁻ z, f (y,z) * forecast J c (y,z) ∂K y) =
      ∫⁻ t, ∫⁻ z, f (y,z) * c (z,t) ∂K y ∂J y := by
  simp only [forecast]
  simp_rw [← lintegral_const_mul _ (show Measurable (fun t ↦ c (_,t)) from
    hc.comp measurable_prodMk_left)]
  exact lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)

end FlagRecovery.Increments
end

/-! ### IncrementBalance -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

variable {c : Z × Z → ℝ≥0∞} {K : Kernel Y Z} [IsMarkovKernel K]


lemma forecast_integral (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    {f : Y × Z → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (v u.1,u.2) * forecast (posterior μ v g) c (v u.1,u.2)
      ∂(μ ⊗ₘ K.comap v hv)) =
    ∫⁻ u, f (v u.1,u.2) * c (u.2,g u.1) ∂(μ ⊗ₘ K.comap v hv) := by
  let H := fun t : Y × Z ↦ ∫⁻ z, f (t.1,z) * c (z,t.2) ∂K t.1
  let Q : Kernel (Y × Z) Z := K.comap Prod.fst measurable_fst
  have hH : Measurable H :=
    Measurable.lintegral_kernel_prod_right (κ := Q)
      (f := fun t z ↦ f (t.1,z) * c (z,t.2)) (by unfold Function.uncurry; fun_prop)
  have h := posterior_integral (μ := μ) hv hg hH (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [mul_one] at h
  have hm : Measurable (fun u : X × Z ↦ f (v u.1,u.2)) := hf.comp
    ((hv.comp measurable_fst).prodMk measurable_snd)
  erw [Measure.lintegral_compProd (hm.mul
    ((measurable_forecast (K := posterior μ v g) hc).comp ((hv.comp measurable_fst).prodMk measurable_snd))),
    Measure.lintegral_compProd (hm.mul (hc.comp (measurable_snd.prodMk (hg.comp measurable_fst))))]
  refine Eq.trans ?_ h.symm
  exact lintegral_congr fun x ↦ swap_test K _ hc hf (v x)

lemma forecast_set (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    {U : Set (Y × Z)} (hU : MeasurableSet U) :
    (∫⁻ u in (fun q : X × Z ↦ (v q.1,q.2)) ⁻¹' U, forecast (posterior μ v g) c (v u.1,u.2)
      ∂(μ ⊗ₘ K.comap v hv)) =
    ∫⁻ u in (fun q : X × Z ↦ (v q.1,q.2)) ⁻¹' U, c (u.2,g u.1) ∂(μ ⊗ₘ K.comap v hv) := by
  have h := forecast_integral (μ := μ) (K := K) hv hg hc
    (measurable_one.indicator hU)
  have hpre : MeasurableSet ((fun q : X × Z ↦ (v q.1,q.2)) ⁻¹' U) :=
    ((hv.comp measurable_fst).prodMk measurable_snd) hU
  rw [← lintegral_indicator hpre,← lintegral_indicator hpre]
  refine Eq.trans ?_ (h.trans ?_)
  · refine lintegral_congr fun x ↦ ?_
    by_cases hx : (v x.1,x.2) ∈ U <;> simp [Set.indicator, hx]
  · refine lintegral_congr fun x ↦ ?_
    by_cases hx : (v x.1,x.2) ∈ U <;> simp [Set.indicator, hx]

end FlagRecovery.Increments
end

/-! ### IncrementForecastLaw -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

open FlagRecovery.PositionTail

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → Z} {v : X → Y}

variable {c : Z × Z → ℝ≥0∞} {K : Kernel Y Z} [IsMarkovKernel K]


lemma bounded_integrable {f : X → ℝ≥0∞} (h : Measurable f) (hl : ∀ x, f x ≤ 1) :
    Integrable (fun x ↦ (f x).toReal) μ :=
  Integrable.of_bound h.ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hl x)).trans_eq ENNReal.toReal_one)

/-- Resample the target independently at the coarser record. After
revealing a finer record, the posterior forecast is exactly a conditional
expectation for this enlarged experiment. -/
lemma forecast_cond (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    (hl : ∀ t, c t ≤ 1) :
    let Q := μ ⊗ₘ K.comap v hv
    let e := fun t : X × Z ↦ (v t.1,t.2)
    let w := fun t ↦ (forecast (posterior μ v g) c (e t)).toReal
    w =ᵐ[Q] Q[fun t ↦ (c (t.2,g t.1)).toReal | MeasurableSpace.comap e inferInstance] := by
  intro Q e w
  have hm : Measurable e := (hv.comp measurable_fst).prodMk measurable_snd
  have hf : Measurable (fun t : X × Z ↦ c (t.2,g t.1)) :=
    hc.comp (measurable_snd.prodMk (hg.comp measurable_fst))
  have hu := measurable_forecast (K := posterior μ v g) hc
  have hw : Measurable[MeasurableSpace.comap e inferInstance] w :=
    hu.ennreal_toReal.comp (comap_measurable e)
  have hi : Integrable w Q := bounded_integrable (hu.comp hm) (fun _ ↦ forecast_le hl _)
  apply ae_eq_condExp_of_forall_setIntegral_eq hm.comap_le
    (bounded_integrable hf (fun _ ↦ hl _)) (fun _ _ _ ↦ hi.integrableOn) _
    hw.stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨U,hU,rfl⟩ _
  have h1 : Measurable (fun t ↦ forecast (posterior μ v g) c (e t)) := hu.comp hm
  unfold w
  rw [integral_toReal h1.aemeasurable
    (ae_of_all _ fun t ↦ lt_of_le_of_lt (forecast_le hl _) ENNReal.one_lt_top),
    integral_toReal hf.aemeasurable (ae_of_all _ fun t ↦ lt_of_le_of_lt (hl _) ENNReal.one_lt_top)]
  exact congrArg ENNReal.toReal (forecast_set hv hg hc hU)

end FlagRecovery.Increments
end

/-! ### IncrementReading -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}
    {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]

def more (v : (ℕ → A) → Y) (n : ℕ) (w : ℕ → A) := (v w,takeWord n w)

@[fun_prop] lemma measurable_more (hv : Measurable v) (n : ℕ) :
    Measurable (more v n) := hv.prodMk (measurable_takeWord n)

def liftWord (v : (ℕ → A) → Y) (n : ℕ) (t : (ℕ → A) × Z) :=
  (more v n t.1,t.2)

@[fun_prop] lemma measurable_liftWord (hv : Measurable v) (n : ℕ) :
    Measurable (liftWord (Z := Z) v n) :=
  ((measurable_more hv n).comp measurable_fst).prodMk measurable_snd

def reading (Z : Type*) [MeasurableSpace Z] (hv : Measurable v) :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ → A) × Z)) where
  seq n := MeasurableSpace.comap (liftWord (Z := Z) v n) inferInstance
  mono' := by
    intro i j h
    let R := fun t : (ℕ → A) × Z ↦ ((v t.1,t.1),t.2)
    have g := grows (Y := Y) (A := A) (Z := Z) h
    have e := MeasurableSpace.comap_mono (g := R) g
    unfold news at e
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp] at e
    exact e
  le' n := (measurable_liftWord hv n).comap_le

lemma reading_all (hv : Measurable v) :
    (⨆ n, reading Z hv n) = (inferInstance : MeasurableSpace ((ℕ → A) × Z)) := by
  apply le_antisymm (iSup_le (reading Z hv).le)
  let R := fun t : (ℕ → A) × Z ↦ ((v t.1,t.1),t.2)
  have he := MeasurableSpace.comap_mono (g := R) (reveals (Y := Y) (A := A) (Z := Z))
  rw [MeasurableSpace.comap_iSup] at he
  have hx (n : ℕ) : MeasurableSpace.comap R (news Y A Z n) = reading Z hv n := by
    unfold news
    rw [MeasurableSpace.comap_comp]
    rfl
  simp_rw [hx] at he
  refine le_trans ?_ he
  have hu : Measurable[MeasurableSpace.comap R inferInstance,
      Prod.instMeasurableSpace] (id : (ℕ → A) × Z → _) :=
    (comap_measurable R).fst.snd.prodMk (comap_measurable R).snd
  exact fun _ hs ↦ hu hs

end FlagRecovery.Increments
end

/-! ### IncrementForecastLimit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}
    {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]

variable [StandardBorelSpace Z] [Nonempty Z] {c : Z × Z → ℝ≥0∞}

open FlagRecovery.PositionTail


lemma forecast_law (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    (hl : ∀ t, c t ≤ 1) :
    ∀ᵐ u ∂(μ ⊗ₘ (posterior μ v g).comap v hv),
      Tendsto (fun n ↦ (forecast (posterior μ (more v n) g) c (liftWord v n u)).toReal)
        atTop (𝓝 (c (u.2,g u.1)).toReal) := by
  let K := posterior μ v g
  let Q := μ ⊗ₘ K.comap v hv
  let f := fun u : (ℕ → A) × Z ↦ c (u.2,g u.1)
  have hf : Measurable f := hc.comp (measurable_snd.prodMk (hg.comp measurable_fst))
  have hi : Integrable (fun u ↦ (f u).toReal) Q := bounded_integrable hf (fun _ ↦ hl _)
  have hs := hi.tendsto_ae_condExp (ℱ := reading Z hv)
    (hf.ennreal_toReal.stronglyMeasurable.mono (reading_all hv).ge)
  have he : ∀ᵐ u ∂Q, ∀ n,
      (forecast (posterior μ (more v n) g) c (liftWord v n u)).toReal =
        (Q[fun t ↦ (f t).toReal | reading Z hv n]) u := by
    rw [ae_all_iff]
    intro n
    let J : Kernel (Y × (Fin n → A)) Z := K.comap Prod.fst measurable_fst
    exact forecast_cond (μ := μ) (K := J) (measurable_more hv n) hg hc hl
  filter_upwards [hs,he] with u hu hu'
  exact hu.congr' (Eventually.of_forall fun n ↦ (hu' n).symm)

lemma match_forecast (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    (hl : ∀ t, c t ≤ 1) (hd : ∀ t, c (t,t) = 0) (h : atomic μ v g) :
    ∀ᵐ w ∂μ, Tendsto (fun n ↦ (forecast (posterior μ (more v n) g) c (more v n w,g w)).toReal)
      atTop (𝓝 0) := by
  have ht := (graph_ac hv hg h).ae_le (forecast_law hv hg hc hl)
  have hm : Measurable (fun w ↦ (w,g w)) := measurable_id.prodMk hg
  filter_upwards [ae_of_ae_map hm.aemeasurable ht] with w hw
  simp only [hd, ENNReal.toReal_zero] at hw
  exact hw

end FlagRecovery.Increments
end

/-! ### IncrementAtomicLimit -/

noncomputable section

open Set Filter
open scoped Topology

open Real

namespace FlagRecovery.Increments


open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.Decoder.PairCost

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]
    {v : (ℕ → A) → Y} {g : (ℕ → A) → Z}
    {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]

variable [StandardBorelSpace Z] [Nonempty Z] {c : Z × Z → ℝ≥0∞}

open FlagRecovery.PositionTail


/-- Agreement with increasing information for arbitrary bounded tests
which vanish on the diagonal. No independence, metric or continuity
condition is imposed. -/
theorem atomic_limit (hv : Measurable v) (hg : Measurable g) (hc : Measurable c)
    (hl : ∀ t, c t ≤ 1) (hd : ∀ t, c (t,t) = 0) (h : atomic μ v g) :
    Tendsto (fun n ↦ dispersion μ (more v n) g (fun t ↦ c t.2)) atTop (𝓝 0) := by
  let F := fun n x ↦ forecast (posterior μ (more v n) g) c (more v n x,g x)
  have hF (n) : Measurable (F n) :=
    (measurable_forecast hc).comp ((measurable_more hv n).prodMk hg)
  have hu : ∀ n, F n ≤ᵐ[μ] fun _ ↦ 1 := fun n ↦ ae_of_all _ fun _ ↦ forecast_le hl _
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := by
    filter_upwards [match_forecast hv hg hc hl hd h] with x hx
    have hy : Tendsto (fun n ↦ ENNReal.ofReal (F n x).toReal) atTop
        (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal hx
    have hf (n) : F n x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (forecast_le hl _)
    simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_toReal (hf _)] using hy
  have e (n) : dispersion μ (more v n) g (fun t ↦ c t.2) = ∫⁻ x, F n x ∂μ :=
    experiment (measurable_more hv n) hg hc
  simp_rw [e]
  simpa using tendsto_lintegral_of_dominated_convergence
    (f := fun _ ↦ 0) (fun _ ↦ 1) hF hu (by simp) ht

end FlagRecovery.Increments
end
