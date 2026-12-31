import CostComparison
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import ConditionalPairs
import WordRates
import SharedMotion

/-! ### PairRestriction -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {S : Set X}

theorem restrict_kl (h : μ ≪ ν) (hS : MeasurableSet S) :
    klDiv (μ.restrict S) (ν.restrict S) =
    ∫⁻ t in S, loss (μ.rnDeriv ν t) ∂ν := by
  have hd : (ν.restrict S).withDensity (μ.rnDeriv ν) = μ.restrict S := by
    rw [← restrict_withDensity hS, Measure.withDensity_rnDeriv_eq μ ν h]
  have he := Measure.rnDeriv_withDensity (ν.restrict S) (μ.measurable_rnDeriv ν)
  rw [hd] at he
  rw [klDiv_eq_lintegral_klFun_of_ac (h.restrict S)]
  apply lintegral_congr_ae
  filter_upwards [he] with t ht
  simp only [ht, loss]

theorem restrict_split (h : μ ≪ ν) (hS : MeasurableSet S) :
    klDiv (μ.restrict S) (ν.restrict S) + klDiv (μ.restrict Sᶜ) (ν.restrict Sᶜ) =
      klDiv μ ν := by
  rw [restrict_kl h hS, restrict_kl h hS.compl, lintegral_add_compl _ hS,
    klDiv_eq_lintegral_klFun_of_ac h]
  rfl

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairBinary -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set X}

open Real in
/-- Project the two laws to a yes/no experiment. All logs are in nats. -/
theorem binary_test (h : klDiv μ ν ≠ ∞) (hS : MeasurableSet S) :
    μ.real S * log (μ.real S / ν.real S) +
    (1 - μ.real S) * log ((1 - μ.real S) / (1 - ν.real S)) ≤ (klDiv μ ν).toReal := by
  have hb := restrict_split (klDiv_ne_top_iff.mp h).1 hS
  have he := add_le_add (mul_log_le_klDiv (μ.restrict S) (ν.restrict S))
    (mul_log_le_klDiv (μ.restrict Sᶜ) (ν.restrict Sᶜ))
  rw [hb] at he
  have ht := (ENNReal.ofReal_le_iff_le_toReal h).mp (ENNReal.ofReal_add_le.trans he)
  have hu (ρ : Measure X) [IsProbabilityMeasure ρ] (A : Set X) :
      (ρ.restrict A).real univ = ρ.real A := by
    simp [measureReal_def]
  rw [hu, hu, hu, hu, measureReal_compl hS, measureReal_compl hS] at ht
  rw [show μ.real univ = 1 by simp, show ν.real univ = 1 by simp] at ht
  linarith only [ht]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairSuccess -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost
open Real

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set X}

lemma nonvanishing (h : μ ≪ ν) (hp : μ.real S ≠ 0) : ν.real S ≠ 0 := by
  intro he
  apply hp
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    (h ((measureReal_eq_zero_iff (measure_ne_top ν _)).mp he))

lemma log_mass (h : μ ≪ ν) (S : Set X) :
    μ.real S * log (μ.real S) ≤ μ.real S * log (μ.real S / ν.real S) := by
  by_cases hp : μ.real S = 0
  · simp [hp]
  rw [log_div hp (nonvanishing h hp)]
  have hq : ν.real S ≤ 1 := by
    simpa using measureReal_mono (μ := ν) (subset_univ S)
  exact mul_le_mul_of_nonneg_left (by linarith only [log_nonpos (by positivity) hq])
    (by positivity)

theorem success (h : klDiv μ ν ≠ ∞) (hS : MeasurableSet S) (hp : 0 < μ.real S) :
    exp (-((klDiv μ ν).toReal + binEntropy (μ.real S)) / μ.real S) ≤ ν.real S := by
  have ha := (klDiv_ne_top_iff.mp h).1
  have hq := nonvanishing ha hp.ne'
  have hx := log_mass ha Sᶜ
  rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS] at hx
  have hk := binary_test h hS
  rw [log_div hp.ne' hq] at hk
  have hpos : 0 < ν.real S := lt_of_le_of_ne (by positivity) hq.symm
  rw [← le_log_iff_exp_le hpos, div_le_iff₀ hp, binEntropy, log_inv, log_inv]
  linarith only [hk, hx]

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairExperiment -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  (ν : Measure Y) [IsProbabilityMeasure ν] (P Q : Kernel Y Z)
  [IsMarkovKernel P] [IsMarkovKernel Q]

/-- First draw one version of the target from P, then a version from Q
which is fresh given the parameter. -/
def experiment (ν : Measure Y) (P Q : Kernel Y Z) :=
  (ν ⊗ₘ P) ⊗ₘ Q.comap Prod.fst measurable_fst

instance : IsProbabilityMeasure (experiment ν P Q) := by
  unfold experiment
  infer_instance

theorem experiment_kl :
    klDiv (experiment ν P P) (experiment ν Q P) = klDiv (ν ⊗ₘ P) (ν ⊗ₘ Q) :=
  klDiv_compProd_left _ _ _

def event {W : Type*} (E : Set W) := E.indicator (1 : W → ℝ≥0∞)

@[fun_prop] theorem measurable_event {W : Type*} [MeasurableSpace W] {E : Set W}
    (hE : MeasurableSet E) : Measurable (event E) := measurable_one.indicator hE

def concatenate (p : (Y × Z) × Z) := (p.1.1,p.1.2,p.2)

@[fun_prop] lemma measurable_concatenate :
    Measurable (concatenate (Y := Y) (Z := Z)) := by unfold concatenate; fun_prop

theorem experiment_cost {E : Set (Y × (Z × Z))} (hE : MeasurableSet E) :
    experiment ν P Q (concatenate ⁻¹' E) = compare ν P Q (event E) := by
  let c := fun p : (Y × Z) × Z ↦ event E (concatenate p)
  have hc : Measurable c := (measurable_event hE).comp measurable_concatenate
  have he : c = event (concatenate ⁻¹' E) := by
    funext x
    by_cases h : concatenate x ∈ E <;>
      simp [c, event, h]
  let R : Kernel (Y × Z) Z := Q.comap Prod.fst measurable_fst
  rw [← lintegral_indicator_one (measurable_concatenate hE)]
  change (∫⁻ p, event (concatenate ⁻¹' E) p ∂(ν ⊗ₘ P) ⊗ₘ R) = _
  rw [← he, Measure.lintegral_compProd hc,
    Measure.lintegral_compProd (hc.lintegral_kernel_prod_right' (κ := R))]
  apply lintegral_congr
  intro y
  have hm : Measurable (fun z ↦ event E (y,z)) :=
    (measurable_event hE).comp measurable_prodMk_left
  exact (lintegral_prod (μ := P y) (ν := Q y) _ hm.aemeasurable).symm

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairSurvival -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

open Real

omit [StandardBorelSpace Z] [Nonempty Z] in
theorem experiment_success {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {P Q : Kernel X Z} [IsMarkovKernel P] [IsMarkovKernel Q]
    {E : Set (X × (Z × Z))} (hE : MeasurableSet E)
    (h : klDiv (ν ⊗ₘ P) (ν ⊗ₘ Q) ≠ ∞)
    (hp : 0 < (compare ν P P (event E)).toReal) :
    let p := (compare ν P P (event E)).toReal
    exp (-((klDiv (ν ⊗ₘ P) (ν ⊗ₘ Q)).toReal + binEntropy p) / p)
      ≤ (compare ν Q P (event E)).toReal := by
  have ht : klDiv (experiment ν P P) (experiment ν Q P) ≠ ∞ := by
    rwa [experiment_kl]
  rw [← experiment_cost ν P P hE] at hp
  have he := success ht (measurable_concatenate hE) hp
  rw [measureReal_def, measureReal_def, experiment_kl, experiment_cost ν P P hE,
    experiment_cost ν Q P hE] at he
  exact he

omit [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] in
lemma lifted_event (E : Set (Y × (Z × Z))) :
    liftCost (Prod.fst : Y × A → Y) (event E) =
      event ((fun p : (Y × A) × (Z × Z) ↦ (p.1.1,p.2)) ⁻¹' E) := by
  funext p
  by_cases h : (p.1.1,p.2) ∈ E <;> simp [liftCost, event, h]

/-- If two independent copies given the extra data agree on a test with
probability p, then copies given only the visible record have the displayed
success probability. No dynamics or regularity of a metric are required. -/
theorem survival (hv : Measurable v) (ha : Measurable a) (hg : Measurable g)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    (h : excess μ v a g ≠ ∞)
    (hp : 0 < (dispersion μ (fun x ↦ (v x,a x)) g (liftCost Prod.fst (event E))).toReal) :
    let p := (dispersion μ (fun x ↦ (v x,a x)) g (liftCost Prod.fst (event E))).toReal
    exp (-((excess μ v a g).toReal + binEntropy p) / p) ≤
      (dispersion μ v g (event E)).toReal := by
  let w := fun x ↦ (v x, a x)
  have hw : Measurable w := hv.prodMk ha
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  haveI := Measure.isProbabilityMeasure_map hw.aemeasurable (μ := μ)
  let Q := posterior μ v g
  let P := posterior μ w g
  have hproj : (μ.map w ⊗ₘ P).map (fun p ↦ (p.1.1, p.2)) = μ.map v ⊗ₘ Q := by
    unfold P Q
    rw [← joint_posterior hg, ← joint_posterior hg, Measure.map_map (by fun_prop) (hw.prodMk hg)]
    rfl
  have hmix := (mixed measurable_fst (measurable_event hE) hproj).2
  have hkl : excess μ v a g = klDiv (μ.map w ⊗ₘ P)
      (μ.map w ⊗ₘ Q.comap Prod.fst measurable_fst) := by
    unfold P
    rw [← joint_posterior hg]
    rfl
  rw [hkl] at h ⊢
  change _ ≤ (compare (μ.map v) Q Q (event E)).toReal
  rw [← hmix, lifted_event]
  rw [lifted_event] at hp
  exact experiment_success ((show Measurable (fun p : (Y × A) × (Z × Z) ↦ (p.1.1,p.2))
    by fun_prop) hE) h hp

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairPrefix -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

variable [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace A] [Nonempty A]
  {T : Ω → Ω}

omit [Nonempty Y] in
theorem relative_excess (hv : Measurable v) (ha : Measurable a) (hg : Measurable g) :
    relative μ (fun x ↦ (v x,g x)) a measurable_fst = excess μ v a g := by
  have h0 : given μ v a (posterior μ v a) = 0 := by
    rw [given, joint_posterior ha, klDiv_self]
  have hm : MeasurableEmbedding (flipLast (Y := Y) (X := Z) (Z := A)) :=
    measurable_flipLast.measurableEmbedding (Function.LeftInverse.injective
      (show Function.LeftInverse flipLast flipLast from fun _ ↦ rfl))
  have he := given_gap (μ := μ) (v := v) (w := a) hg (posterior μ v a)
  rw [h0, zero_add] at he
  refine Eq.trans ?_ he
  unfold relative given refinedGiven
  rw [← embed_kl hm, Measure.map_map hm.measurable ((hv.prodMk hg).prodMk ha)]
  rfl

/-- The two charts are reversible given the letter. Neither a finite mark
entropy nor a finite unconditional letter entropy is assumed here. -/
theorem prefix_excess (D : Record μ v T a) (E : Record μ (fun x ↦ (v x,g x)) T a)
    (hg : Measurable g) (n : ℕ) :
    excess μ v (takeWord n ∘ tape T a) g = n • excess μ v a g := by
  have hw := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  rw [← relative_excess D.observable hw hg, ← relative_excess D.observable D.letter hg]
  exact word_info (b := Prod.fst) E D measurable_fst n

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairMarginal -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

theorem one_marginal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hg : Measurable g)
    {F : Y × Z → ℝ≥0∞} (hF : Measurable F) :
    dispersion μ v g (fun p ↦ F (p.1, p.2.1)) = (∫⁻ x, F (v x, g x) ∂μ) ∧
    dispersion μ v g (fun p ↦ F (p.1, p.2.2)) = (∫⁻ x, F (v x, g x) ∂μ) := by
  rw [← lintegral_map hF (hv.prodMk hg), joint_posterior hg, Measure.lintegral_compProd hF]
  let K := posterior μ v g
  constructor
  · refine lintegral_congr fun y ↦ ?_
    change (∫⁻ p, F (y,p.1) ∂(K y).prod (K y)) = _
    rw [lintegral_prod _ (show Measurable (fun p : Z × Z ↦ F (y,p.1)) by fun_prop).aemeasurable]
    simp [K]
  · refine lintegral_congr fun y ↦ ?_
    change (∫⁻ p, F (y,p.2) ∂(K y).prod (K y)) = _
    rw [lintegral_prod_symm _ (show Measurable (fun p : Z × Z ↦ F (y,p.2)) by
      fun_prop).aemeasurable]
    simp [K]

/-- Any set of possible targets of small diameter provides a test.
A measurable centre of the set need not be selected. -/
theorem pair_success (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hv : Measurable v) (hg : Measurable g)
    {G : Set (Y × Z)} (hG : MeasurableSet G)
    {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    (h : ∀ y z z', (y,z) ∈ G → (y,z') ∈ G → (y,z,z') ∈ E) :
    1 ≤ dispersion μ v g (event E) +
      ((μ.map fun x ↦ (v x,g x)) Gᶜ + (μ.map fun x ↦ (v x,g x)) Gᶜ) := by
  haveI := Measure.isProbabilityMeasure_map hv.aemeasurable (μ := μ)
  have hm := measurable_event hG.compl
  have hpair := one_marginal μ hv hg hm
  rw [← lintegral_indicator_one hG.compl]
  have eq : (∫⁻ z, Gᶜ.indicator (1 : Y × Z → ℝ≥0∞) z ∂μ.map fun x ↦ (v x,g x)) =
      ∫⁻ x, event Gᶜ (v x,g x) ∂μ := lintegral_map hm (hv.prodMk hg)
  rw [eq]
  let f := fun p : Y × (Z × Z) ↦ event Gᶜ (p.1,p.2.1)
  let k := fun p : Y × (Z × Z) ↦ event Gᶜ (p.1,p.2.2)
  have h0 : dispersion μ v g (fun _ ↦ 1) = 1 := compare_const
  have he : dispersion μ v g (event E + (f + k)) =
      dispersion μ v g (event E) + ((∫⁻ x, event Gᶜ (v x,g x) ∂μ) +
        (∫⁻ x, event Gᶜ (v x,g x) ∂μ)) := by
    rw [dispersion_add (measurable_event hE),
      dispersion_add (show Measurable f by unfold f; fun_prop)]
    exact congrArg _ (congrArg₂ (· + ·) hpair.1 hpair.2)
  refine h0.ge.trans ((dispersion_mono ?_).trans_eq he)
  rintro ⟨y,z,z'⟩
  by_cases hu : (y,z) ∈ G
  · by_cases hw : (y,z') ∈ G
    · simp [f, k, event, h _ _ _ hu hw, hu, hw]
    · simp [f, k, event, hu, hw]
  · simp only [Pi.add_apply, f, k, event, indicator_of_mem (mem_compl hu), Pi.one_apply]
    exact le_add_left (le_add_right le_rfl)

end PairCost

end FlagRecovery.Decoder
end

/-! ### PairPrefixSurvival -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal ProbabilityTheory

namespace FlagRecovery.Decoder

namespace PairCost

variable {Ω Y A Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {g : Ω → Z} {a : Ω → A}
    {c : Y × (Z × Z) → ℝ≥0∞} {M : ℝ≥0∞}

open Real

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y] [Nonempty Y] {T : Ω → Ω}

/-- The small ball probability under the coarser posterior, with p measured
under conditioning on the exact prefix. A special case takes E independent of y. -/
theorem prefix_survival (D : Record μ v T a) (B : Record μ (fun x ↦ (v x,g x)) T a)
    (hg : Measurable g) {E : Set (Y × (Z × Z))} (hE : MeasurableSet E)
    (h : excess μ v a g ≠ ∞) (n : ℕ)
    (hp : 0 < (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g
      (liftCost Prod.fst (event E))).toReal) :
    let p := (dispersion μ (fun x ↦ (v x,takeWord n (tape T a x))) g
      (liftCost Prod.fst (event E))).toReal
    exp (-((n : ℝ) * (excess μ v a g).toReal + binEntropy p) / p) ≤
      (dispersion μ v g (event E)).toReal := by
  have hw := (measurable_takeWord n).comp (measurable_tape D.shift D.letter)
  have hx := prefix_excess D B hg n
  rw [nsmul_eq_mul] at hx
  have hfin : excess μ v (takeWord n ∘ tape T a) g ≠ ∞ := hx.trans_ne
    (ENNReal.mul_ne_top (by finiteness) h)
  have he := survival D.observable hw hg hE hfin hp
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_natCast] at he
  exact he

end PairCost

end FlagRecovery.Decoder
end
