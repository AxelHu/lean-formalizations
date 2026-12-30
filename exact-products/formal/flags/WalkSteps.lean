import JumpEvents

/-! A real martingale with an upper conditional second moment
and a lower conditional truncated second moment. Nothing is required
of the size of the starting value. -/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L : ℝ}

def diff (X : ℕ → Ω → ℝ) (i h : ℕ) : Ω → ℝ := X (i+h) - X i

omit m₀ in
theorem diff_next (X : ℕ → Ω → ℝ) (i h : ℕ) :
    diff X i (h+1) = diff X i h + diff X (i+h) 1 := by
  ext x
  simp only [diff, Pi.add_apply, Pi.sub_apply, Nat.add_assoc]
  ring

omit m₀ in
@[simp] theorem diff_zero (X : ℕ → Ω → ℝ) (i : ℕ) : diff X i 0 = 0 := by
  simp [diff]

structure Walk (μ : Measure Ω) (X : ℕ → Ω → ℝ) (a V L : ℝ) where
  past : ℕ → MeasurableSpace Ω
  sub : ∀ i, past i ≤ m₀
  mono : Monotone past
  seen : ∀ i, Measurable[past i] (X i)
  first : ∀ i, Integrable (diff X i 1) μ
  square : ∀ i, Integrable (fun x => (diff X i 1 x)^2) μ
  mart : ∀ i, μ[diff X i 1 | past i] =ᵐ[μ] 0
  low : ∀ i, (fun _ => a) ≤ᵐ[μ] μ[fun x => min ((diff X i 1 x)^2) (L^2) | past i]
  high : ∀ i, μ[fun x => (diff X i 1 x)^2 | past i] ≤ᵐ[μ] (fun _ => V)

namespace Walk
variable (p : Walk μ X a V L)
include p

omit [IsFiniteMeasure μ] in
theorem visible (i h : ℕ) : Measurable[p.past (i+h)] (diff X i h) := by
  exact (p.seen (i+h)).sub ((p.seen i).mono (p.mono (Nat.le_add_right i h)) le_rfl)

omit [IsFiniteMeasure μ] in
theorem measurable (i h : ℕ) : Measurable (diff X i h) :=
  (p.visible i h).mono (p.sub _) le_rfl

omit [IsFiniteMeasure μ] in
theorem integrable (i h : ℕ) : Integrable (diff X i h) μ := by
  induction h with
  | zero => rw [diff_zero]; exact integrable_zero _ _ _
  | succ h ih => rw [diff_next]; exact ih.add (p.first _)

omit [IsFiniteMeasure μ] in
theorem squared (i h : ℕ) : Integrable (fun x => (diff X i h x)^2) μ := by
  induction h with
  | zero => simp
  | succ h ih =>
    refine ((ih.add (p.square (i+h))).const_mul 2).mono'
      ((p.measurable i _).pow_const _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [diff_next, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith only [sq_nonneg (diff X i h x - diff X (i+h) 1 x)]

theorem test_step (i : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    {f : Ω → ℝ} (mf : Measurable[p.past i] f) (mix : Integrable (f * diff X i 1) μ) :
    (∫ x in S, f x * diff X i 1 x ∂μ) = 0 := by
  change (∫ x in S, (f * diff X i 1) x ∂μ) = _
  rw [← setIntegral_condExp (p.sub i) mix hs]
  have t := condExp_mul_of_stronglyMeasurable_left mf.stronglyMeasurable mix (p.first i)
  have e : μ[f * diff X i 1 | p.past i] =ᵐ[μ] 0 := by
    filter_upwards [t,p.mart i] with x hx he
    simp [hx,he]
  rw [integral_congr_ae (ae_restrict_of_ae e)]
  simp

omit [IsFiniteMeasure μ] in
theorem pair (i h : ℕ) {f : Ω → ℝ} (mf : Measurable[p.past i] f) (b : ∀ x, |f x| ≤ 1) :
    Integrable (f * diff X i h) μ := by
  apply (p.integrable i h).bdd_mul (c := 1) (mf.mono (p.sub i) le_rfl).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact b x

theorem orth (i h : ℕ) (S : Set Ω) (hs : MeasurableSet[p.past i] S) (f : Ω → ℝ)
    (mf : Measurable[p.past i] f) (b : ∀ x, |f x| ≤ 1) :
    (∫ x in S, f x * diff X i h x ∂μ) = 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have le := p.mono (Nat.le_add_right i h)
    have g := mf.mono le le_rfl
    have t := p.pair i h mf b
    have u := p.pair (i+h) 1 g b
    rw [diff_next]
    simp only [Pi.add_apply, mul_add]
    erw [integral_add t.integrableOn u.integrableOn, ih, p.test_step _ (le S hs) g u]
    exact add_zero _

omit [IsFiniteMeasure μ] in
theorem capped (i : ℕ) : Integrable (fun x => min ((diff X i 1 x)^2) (L^2)) μ :=
  by
    refine (p.square i).mono' ((((p.measurable i 1).pow_const 2).min measurable_const).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _

theorem truncated (i : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S) :
    a * μ.real S ≤ ∫ x in S, min ((diff X i 1 x)^2) (L^2) ∂μ := by
  rw [← setIntegral_condExp (p.sub i) (p.capped i) hs]
  have b := integral_mono_ae (integrable_const a)
    (integrable_condExp.integrableOn (s := S)) (ae_restrict_of_ae (p.low i))
  simpa [mul_comm] using b

theorem second (i : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S) :
    (∫ x in S, (diff X i 1 x)^2 ∂μ) ≤ V * μ.real S := by
  rw [← setIntegral_condExp (p.sub i) (p.square i) hs]
  have b := integral_mono_ae (integrable_condExp.integrableOn (s := S))
    (integrable_const V) (ae_restrict_of_ae (p.high i))
  simpa [mul_comm] using b

end Walk
end FlagRecovery.SmallBall
