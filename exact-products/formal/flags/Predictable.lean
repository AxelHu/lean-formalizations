import CountableTests
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Predictors use only a fixed label, an initial independent reference,
and the observed past. This argument works with a conditional kernel
for the next step. It puts no bound on the number of possible pasts.
-/

noncomputable section
namespace FlagRecovery.Test
open MeasureTheory Filter Function ProbabilityTheory Real
open scoped ENNReal

variable {Ω B Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
  [MeasurableSpace Z] {μ : Measure Ω}

/-- One predictable update. The label stays fixed when the prediction
is chosen. The history and the kernel can change from step to step. -/
structure Update (μ : Measure Ω) (M N : Ω → ℝ≥0∞)
    (B Z : Type*) [MeasurableSpace B] [MeasurableSpace Z] where
  history : Ω → B
  next : Ω → Z
  kernel : Kernel B Z
  markov : IsMarkovKernel kernel
  past : B → ℝ≥0∞
  factor : B × Z → ℝ≥0∞
  mh : Measurable history
  mz : Measurable next
  mp : Measurable past
  mf : Measurable factor
  law : μ.map (fun x => (history x, next x)) = (μ.map history).compProd kernel
  normalized : ∀ᵐ b ∂μ.map history, (∫⁻ z, factor (b,z) ∂kernel b) ≤ 1
  old : ∀ᵐ x ∂μ, M x = past (history x)
  new : ∀ᵐ x ∂μ, N x = past (history x) * factor (history x, next x)

variable [IsProbabilityMeasure μ]

theorem Update.bound {M N : Ω → ℝ≥0∞} (u : Update μ M N B Z) :
    (∫⁻ x, N x ∂μ) ≤ ∫⁻ x, M x ∂μ := by
  letI := u.markov
  letI := Measure.isProbabilityMeasure_map u.mh.aemeasurable (μ := μ)
  let g (t : B × Z) := u.past t.1 * u.factor t
  have mg : Measurable g := (u.mp.comp measurable_fst).mul u.mf
  rw [lintegral_congr_ae u.new, lintegral_congr_ae u.old]
  change (∫⁻ x, g (u.history x, u.next x) ∂μ) ≤ _
  rw [← lintegral_map mg (u.mh.prodMk u.mz), u.law,
    Measure.lintegral_compProd mg, ← lintegral_map u.mp u.mh]
  refine lintegral_mono_ae ?_
  filter_upwards [u.normalized] with b h
  change (∫⁻ z, u.past b * u.factor (b,z) ∂u.kernel b) ≤ _
  have mf : Measurable fun z => u.factor (b,z) :=
    u.mf.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ mf]
  exact (mul_le_mul_of_nonneg_left h (zero_le _)).trans_eq (mul_one _)

theorem run (M : ℕ → Ω → ℝ≥0∞) {n : ℕ}
    (updates : ∀ i, i < n → Update μ (M i) (M (i+1)) B Z) :
    (∫⁻ x, M n x ∂μ) ≤ ∫⁻ x, M 0 x ∂μ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (updates n (Nat.lt_succ_self _)).bound.trans
      (ih fun i h => updates i (Nat.lt_succ_of_lt h))

/-- The terminal result can select a label with knowledge of all
future letters. It pays only the weight of this label. -/
theorem predict [Countable I] (M : ℕ → I → ℕ → Ω → ℝ≥0∞)
    (endTime : ℕ → ℕ)
    (updates : ∀ h c i, i < endTime h → Update μ (M h c i) (M h c (i+1)) B Z)
    (initial : ∀ h c, ∀ᵐ x ∂μ, M h c 0 x = 1)
    (meas : ∀ h c, Measurable (M h c (endTime h)))
    {p : ℕ → I → ℝ≥0∞} (weights : ∀ h, ∑' c, p h c ≤ 1) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in atTop,
      ∀ c, p h c * M h c (endTime h) x < ENNReal.ofReal (exp (ε * h)) := by
  refine all_labels meas ?_ ENNReal.one_ne_top weights
  intro h c
  refine (run (M h c) (updates h c)).trans ?_
  rw [lintegral_congr_ae (initial h c)]
  simp

end FlagRecovery.Test
