import CountableTests
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Transfer at a single sampled point for Borel data, with countable
overlapping enlargements of the grid. The density is not estimated
elsewhere on the cell, and may vanish under the reference measure.
-/

noncomputable section
namespace FlagRecovery.Test
open MeasureTheory Filter Function Set ProbabilityTheory
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω]
variable {μ ν : Measure Ω}

def cellTest (μ ν : Measure Ω) (A : Set Ω) :=
  A.indicator fun x => (ν A)⁻¹ / μ.rnDeriv ν x

theorem cell_measurable {A : Set Ω} (ha : MeasurableSet A) :
    Measurable (cellTest μ ν A) :=
  (measurable_const.div (μ.measurable_rnDeriv ν)).indicator ha

theorem cell_fair [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ac : μ ≪ ν) {A : Set Ω} (ha : MeasurableSet A) :
    (∫⁻ x, cellTest μ ν A x ∂μ) ≤ 1 := by
  unfold cellTest
  rw [lintegral_indicator ha, ← setLIntegral_rnDeriv_mul ac
    (measurable_const.div (μ.measurable_rnDeriv ν)).aemeasurable ha]
  refine (lintegral_mono (g := fun _ => (ν A)⁻¹) (fun _ => ENNReal.mul_div_le)).trans ?_
  rw [setLIntegral_const, mul_comm]
  exact ENNReal.mul_inv_le_one _

variable [Countable I]

def multiplicity (A : I → Set Ω) (x : Ω) : ℝ≥0∞ :=
  ∑' i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x

theorem bounded_overlap [IsProbabilityMeasure μ] {A : I → Set Ω}
    (ha : ∀ i, MeasurableSet (A i)) {C : ℝ≥0∞}
    (overlap : ∀ᵐ x ∂μ, multiplicity A x ≤ C) :
    ∑' i, μ (A i) ≤ C := by
  have h := lintegral_mono_ae (f := multiplicity A) (g := fun _ => C) overlap
  unfold multiplicity at h
  rw [lintegral_tsum (fun i => (measurable_const.indicator (ha i)).aemeasurable)] at h
  have row (i : I) : (∫⁻ x, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = μ (A i) := by
    rw [lintegral_indicator_const (ha i), one_mul]
  simp only [row, lintegral_const, measure_univ, mul_one] at h
  exact h

theorem sampled [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (ac : μ ≪ ν) {A : I → Set Ω} (ha : ∀ i, MeasurableSet (A i))
    {C : ℝ≥0∞} (overlap : ∀ᵐ x ∂μ, multiplicity A x ≤ C)
    (q : Ω → I) (live : ∀ᵐ x ∂μ, x ∈ A (q x)) :
    (∫⁻ x, μ (A (q x)) * ((ν (A (q x)))⁻¹ / μ.rnDeriv ν x) ∂μ) ≤ C := by
  have test := integral_mix
    (L := fun i => cellTest μ ν (A i)) (fun i => cell_measurable (ha i))
    (fun i => cell_fair ac (ha i)) (bounded_overlap ha overlap)
  refine (lintegral_mono_ae ?_).trans test
  filter_upwards [live] with x hx
  have hi := ENNReal.le_tsum (f := fun i => μ (A i) * cellTest μ ν (A i) x) (q x)
  rw [cellTest, indicator_of_mem hx] at hi
  exact hi

variable {B : Type*} [MeasurableSpace B]

theorem on_base {β : Measure B} [IsProbabilityMeasure β]
    {κ : Kernel B Ω} [IsMarkovKernel κ]
    {ν : B → Measure Ω} [∀ b, IsFiniteMeasure (ν b)]
    {A : B → I → Set Ω} {C : ℝ≥0∞} {q : B → Ω → I}
    (ac : ∀ᵐ b ∂β, κ b ≪ ν b) (ha : ∀ᵐ b ∂β, ∀ i, MeasurableSet (A b i))
    (overlap : ∀ᵐ b ∂β, ∀ᵐ x ∂κ b, multiplicity (A b) x ≤ C)
    (live : ∀ᵐ b ∂β, ∀ᵐ x ∂κ b, x ∈ A b (q b x))
    {M : B × Ω → ℝ≥0∞} (meas : Measurable M)
    (eq : ∀ᵐ b ∂β, ∀ᵐ x ∂κ b, M (b,x) =
      κ b (A b (q b x)) * ((ν b (A b (q b x)))⁻¹ / (κ b).rnDeriv (ν b) x)) :
    (∫⁻ t, M t ∂β.compProd κ) ≤ C := by
  rw [Measure.lintegral_compProd meas]
  refine (lintegral_mono_ae (g := fun _ => C) ?_).trans_eq (by simp)
  filter_upwards [ac, ha, overlap, live, eq] with b h g o v e
  rw [lintegral_congr_ae e]
  exact sampled h g o (q b) v

end FlagRecovery.Test
