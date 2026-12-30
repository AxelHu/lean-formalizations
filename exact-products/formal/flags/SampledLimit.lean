import SampledDensity

/-!
The conditioning experiment, its density, all cells and the sampled
label may depend on time. Only the overlap bound is uniform. The
test is applied on the original probability space, so there is no
independence requirement between experiments.
-/

noncomputable section
namespace FlagRecovery.Test
open MeasureTheory Filter Function Set ProbabilityTheory Real
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The measured score is a version of the ratio in the fibre,
pulled back to the original sample space. -/
structure Reading (μ : Measure Ω) (score : Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (B Z I : Type*) [MeasurableSpace B] [MeasurableSpace Z] where
  data : Ω → B × Z
  base : Measure B
  fibre : Kernel B Z
  ref : B → Measure Z
  cell : B → I → Set Z
  chosen : B → Z → I
  test : B × Z → ℝ≥0∞
  bp : IsProbabilityMeasure base
  fm : IsMarkovKernel fibre
  fr : ∀ b, IsFiniteMeasure (ref b)
  md : Measurable data
  mt : Measurable test
  law : μ.map data = base.compProd fibre
  ac : ∀ᵐ b ∂base, fibre b ≪ ref b
  mc : ∀ᵐ b ∂base, ∀ i, MeasurableSet (cell b i)
  overlap : ∀ᵐ b ∂base, ∀ᵐ x ∂fibre b, multiplicity (cell b) x ≤ C
  live : ∀ᵐ b ∂base, ∀ᵐ x ∂fibre b, x ∈ cell b (chosen b x)
  ratio : ∀ᵐ b ∂base, ∀ᵐ x ∂fibre b, test (b,x) =
    fibre b (cell b (chosen b x)) *
      ((ref b (cell b (chosen b x)))⁻¹ / (fibre b).rnDeriv (ref b) x)
  sampled : score = test ∘ data

variable {B Z I : Type*} [MeasurableSpace B] [MeasurableSpace Z] [Countable I]
  {C : ℝ≥0∞}

theorem Reading.bound {M : Ω → ℝ≥0∞} (r : Reading μ M C B Z I) :
    (∫⁻ x, M x ∂μ) ≤ C := by
  letI := r.bp
  letI := r.fm
  letI := r.fr
  rw [r.sampled]
  change (∫⁻ x, r.test (r.data x) ∂μ) ≤ C
  rw [← lintegral_map r.mt r.md, r.law]
  exact on_base r.ac r.mc r.overlap r.live r.mt r.ratio

theorem transfer {M : ℕ → Ω → ℝ≥0∞} (finite : C ≠ ∞)
    (r : ∀ n, Reading μ (M n) C B Z I) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      M n x < ENNReal.ofReal (exp (ε * n)) := by
  have meas (n : ℕ) : Measurable (M n) := by
    rw [(r n).sampled]
    exact (r n).mt.comp (r n).md
  have all (k : ℕ) := subexp meas finite (fun n => (r n).bound)
    (a := 1 / ((k:ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr all] with x hx
  intro ε pos
  obtain ⟨k, small⟩ := exists_nat_one_div_lt pos
  filter_upwards [hx k] with n hn
  exact hn.trans_le (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg _))))

end FlagRecovery.Test
