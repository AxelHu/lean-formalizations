import Increments.Decoder
import Angular.Stationary

/-! # Changing the one-letter law on each fibre -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Ratio

variable {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A] [StandardBorelSpace A]
    {ν : Measure Y} [IsProbabilityMeasure ν] {K L : Kernel Y A}
    [IsMarkovKernel K] [IsMarkovKernel L]

/-- On almost every fibre we can use the joint likelihood against arbitrary
nonnegative measurable tests. The null set is independent of the test. -/
theorem reverse (h : ν ⊗ₘ K ≪ ν ⊗ₘ L) :
    ∀ᵐ y ∂ν, ∀ f : A → ℝ≥0∞, Measurable f →
      (∫⁻ b, mass (-llr (ν ⊗ₘ K) (ν ⊗ₘ L) (y,b)) * f b ∂K y) ≤
      ∫⁻ b, f b ∂L y := by
  have hac : ∀ᵐ y ∂ν, K y ≪ L y := h.kernel_of_compProd
  have he : (ν ⊗ₘ K).rnDeriv (ν ⊗ₘ L) =ᵐ[ν ⊗ₘ L]
      (fun p ↦ K.rnDeriv L p.1 p.2) := by
    have hc : ∀ᵐ y ∂ν, K y = L.withDensity (K.rnDeriv L) y :=
      hac.mono fun _ hy ↦ (Kernel.withDensity_rnDeriv_eq hy).symm
    rw [Measure.compProd_congr hc,Measure.compProd_withDensity (K.measurable_rnDeriv L)]
    exact Measure.rnDeriv_withDensity _ (K.measurable_rnDeriv L)
  filter_upwards [hac, Measure.ae_ae_of_ae_compProd
    (p := fun p ↦ (ν ⊗ₘ K).rnDeriv (ν ⊗ₘ L) p = K.rnDeriv L p.1 p.2) he] with y hy h₁
  intro f hf
  refine le_trans ?_ (Likelihood.remove hy hf)
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hy.ae_le h₁,hy.ae_le (K.rnDeriv_eq_rnDeriv_measure (η := L) (a := y))]
    with b hb hb'
  simp only [mass,llr,hb,hb']

end Ratio

section Rate

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}

def info (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (z : Ω → Z) (a : Ω → A) :=
  Wagers.channel μ v z a (posterior μ v a)

def alternative (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (Z : Type*)
    [MeasurableSpace Z] (a : Ω → A) : Kernel (Y × Z) A :=
  (posterior μ v a).comap Prod.fst measurable_fst

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (Z : Type*)
    [MeasurableSpace Z] (a : Ω → A) : IsMarkovKernel (alternative μ v Z a) := by
  unfold alternative
  infer_instance

def step (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (z : Ω → Z) (a : Ω → A) :=
  let P := μ.map (pair (pair v z) a)
  llr P (Wagers.independent P (posterior μ v a))

def reading (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (z : Ω → Z) (a : Ω → A) :=
  step μ v z a ∘ pair (pair v z) a

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [StandardBorelSpace Z] in
theorem characteristics (hv : Measurable v) (hz : Measurable z) (ha : Measurable a)
    (hi : info μ v z a ≠ ∞) :
    Measurable (reading μ v z a) ∧ Integrable (reading μ v z a) μ ∧
      (∫ x, reading μ v z a x ∂μ) = (info μ v z a).toReal := by
  let P := μ.map (pair (pair v z) a)
  let Q := Wagers.independent P (posterior μ v a)
  have hm := (hv.prodMk hz).prodMk ha
  haveI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hh : klDiv P Q ≠ ∞ := hi
  obtain ⟨h₁,h₂⟩ := klDiv_ne_top_iff.mp hh
  refine ⟨(measurable_llr P Q).comp hm,h₂.comp_measurable hm,?_⟩
  change (∫ x, llr P Q (pair (pair v z) a x) ∂μ) = (klDiv P Q).toReal
  rw [toReal_klDiv h₁ h₂,probReal_univ,probReal_univ,add_sub_cancel_right]
  exact (integral_map hm.aemeasurable (measurable_llr P Q).aestronglyMeasurable).symm

omit [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace Y] [StandardBorelSpace Z] in
theorem conditional (hv : Measurable v) (hz : Measurable z) (ha : Measurable a)
    (hi : info μ v z a ≠ ∞) :
    ∀ᵐ y ∂μ.map (pair v z), ∀ f : A → ℝ≥0∞, Measurable f →
      (∫⁻ b, mass (-step μ v z a (y,b)) * f b ∂posterior μ (pair v z) a y) ≤
      ∫⁻ b, f b ∂posterior μ v a y.1 := by
  let P := μ.map (pair (pair v z) a)
  let Q := Wagers.independent P (posterior μ v a)
  have hm : Measurable (pair v z) := hv.prodMk hz
  haveI : IsProbabilityMeasure (μ.map (pair v z)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have he : P = μ.map (pair v z) ⊗ₘ posterior μ (pair v z) a :=
    by
      have e := Measure.disintegrate P P.condKernel
      have h : P.fst = μ.map (pair v z) := Measure.fst_map_prodMk ha
      rw [h] at e
      exact e.symm
  have he' : Q = μ.map (pair v z) ⊗ₘ alternative μ v Z a := by
    unfold Q Wagers.independent
    have h : P.fst = μ.map (pair v z) := Measure.fst_map_prodMk ha
    rw [h]
    rfl
  have hac : P ≪ Q := (klDiv_ne_top_iff.mp (show klDiv P Q ≠ ∞ from hi)).1
  rw [he,he'] at hac
  change ∀ᵐ y ∂μ.map (pair v z), ∀ f : A → ℝ≥0∞, Measurable f →
      (∫⁻ b, mass (-llr P Q (y,b)) * f b ∂posterior μ (pair v z) a y) ≤
      ∫⁻ b, f b ∂alternative μ v Z a y
  rw [he,he']
  exact reverse hac

end Rate

end Forecasts
end
