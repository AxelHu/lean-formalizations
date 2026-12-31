import Paired.Family

/-! # Cauchy–Schwarz on the block and iteration on families -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Paired
universe u

section Residual

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} [IsProbabilityMeasure p] {μ : Measure X}
    {S : Type u} [MeasurableSpace S] {τ : Measure S} [SFinite τ]
    {U : Profile μ J} {q : ℝ}

structure Rule (p : Measure W) (U : Profile μ J) (q : ℝ) where
  step : W × X → X
  law : MeasurePreserving step (p.prod μ) μ
  f : Front p J
  base : X → ℝ
  base_nn : ∀ x, 0 ≤ base x
  base_fin : Integrable base μ
  B : W × X → ℝ
  nn : ∀ w x, 0 ≤ B (w,x)
  finite : ∀ x, Integrable (fun w ↦ B (w,x)) p
  budget : ∀ x, (∫ w, B (w,x) ∂p) ≤ q^2
  move : ∀ j w x, U.value (j,step (w,x)) ≤ (base (step (w,x)))^2 +
    B (w,x) * (f.A (j,w) * U.value (f.pull (j,w),x))

namespace Rule
variable (h : Rule p U q) (r : Family τ J)

def spent (x : X) (w : W) := ∫ s, U.cell (r.expand h.f) x (s,w) ∂τ

lemma spent_finite (x : X) : Integrable (h.spent r x) p :=
  (U.cell_finite (r.expand h.f) x).integral_prod_right

lemma spent_nn (x : X) (w : W) : 0 ≤ h.spent r x w :=
  integral_nonneg fun s ↦ U.cell_nn (r.expand h.f) x (s,w)

lemma spent_eq (x : X) : (∫ w, h.spent r x w ∂p) = U.avg (r.expand h.f) x :=
  (integral_prod_symm _ (U.cell_finite (r.expand h.f) x)).symm

lemma shift (x : X) : ∀ᵐ w ∂p, U.gauge r (h.step (w,x)) - h.base (h.step (w,x)) ≤
    √(h.B (w,x)) * √(h.spent r x w) := by
  filter_upwards [(U.cell_finite (r.expand h.f) x).prod_left_ae] with w hw
  apply roots (h.base_nn _) (h.nn _ _) (h.spent_nn r x w)
  let y := h.step (w,x)
  calc
    _ ≤ ∫ s, (r.wt s * h.base y ^ 2 +
          h.B (w,x) * U.cell (r.expand h.f) x (s,w)) ∂τ := by
      apply integral_mono (U.cell_finite r y) ((r.finite.mul_const _).add (hw.const_mul _))
      intro s
      apply (mul_le_mul_of_nonneg_left (h.move (r.probe s) w x) (r.nn s)).trans
      simp only [Profile.cell,Family.expand,Family.evolve,y,Pi.add_apply]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [integral_add (r.finite.mul_const _) (hw.const_mul _),integral_mul_const,
        integral_const_mul]
      exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) r.budget) le_rfl

end Rule

end Residual

section Stationary

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} [IsProbabilityMeasure p] {μ : Measure X}
    {S : Type u} [MeasurableSpace S] {τ : Measure S} [SFinite τ]
    {U : Profile μ J} {q : ℝ}

variable [SFinite μ]

lemma read_stationary {T : W × X → X} (hl : MeasurePreserving T (p.prod μ) μ)
    {g : X → ℝ} (hg : Integrable g μ) :
    (∫ x, ∫ w, (g ∘ T) (w,x) ∂p ∂μ) = ∫ x, g x ∂μ := by
  have he : Integrable (g ∘ T) (p.prod μ) := hl.integrable_comp_of_integrable hg
  rw [← integral_prod_symm _ he]
  have hm : Integrable g ((p.prod μ).map T) := by rwa [hl.map_eq]
  exact (integral_map hl.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (congrArg (fun ψ ↦ ∫ x, g x ∂ψ) hl.map_eq)

namespace Rule
variable (h : Rule p U q) (r : Family τ J)

/-- The new probe depends on the very same letter that moves the state. -/
theorem transfer (hq : 0 < q) :
    (∫ x, U.gauge r x ∂μ) ≤ (∫ x, h.base x ∂μ) + q*(∫ x, U.gauge (r.expand h.f) x ∂μ) := by
  have h₁ := h.law.integrable_comp_of_integrable (U.gauge_finite r)
  have h₂ := h.law.integrable_comp_of_integrable h.base_fin
  have h₃ := (U.gauge_finite (r.expand h.f)).const_mul q
  rw [← read_stationary h.law (U.gauge_finite r),← read_stationary h.law h.base_fin,
    ← integral_const_mul,← integral_add h₂.integral_prod_right h₃]
  apply integral_mono_ae h₁.integral_prod_right (h₂.integral_prod_right.add h₃)
  filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae] with x hx hy
  have he := step_mean hq hx hy (h.finite x) (h.spent_finite r x)
    (fun w ↦ h.nn w x) (h.spent_nn r x) (h.budget x) (h.shift r x)
  rw [h.spent_eq] at he
  exact he

end Rule

end Stationary

section Contract

variable {W : Type u} {X J : Type*} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace J]
    {p : Measure W} [IsProbabilityMeasure p] {μ : Measure X} [IsProbabilityMeasure μ]
    {U : Profile μ J} {q : ℝ}

namespace Rule
variable (h : Rule p U q)

theorem iterate (hq : 0 < q) (hlt : q < 1) (n : ℕ) :
    ∀ {S : Type u} [MeasurableSpace S] {τ : Measure S} [IsProbabilityMeasure τ]
      (r : Family τ J), (∫ x, U.gauge r x ∂μ) ≤
        (∫ x, h.base x ∂μ)/(1-q) + q^n * ∫ x, U.size x ∂μ := by
  induction n with
  | zero =>
    intro S _ τ _ r
    rw [pow_zero,one_mul]
    exact (integral_mono (U.gauge_finite r) U.finite (U.gauge_le r)).trans
      (le_add_of_nonneg_left (div_nonneg (integral_nonneg h.base_nn) (sub_nonneg.mpr hlt.le)))
  | succ n ih =>
    intro S _ τ _ r
    have hi := mul_le_mul_of_nonneg_left (ih (r.expand h.f)) hq.le
    apply (h.transfer r hq).trans (le_trans (add_le_add le_rfl hi) ?_)
    have he := div_mul_cancel₀ (∫ x, h.base x ∂μ) (sub_pos.mpr hlt).ne'
    rw [pow_succ]
    linarith

theorem paired_bound (hq : 0 < q) (hlt : q < 1) (j : J) :
    (∫ x, √(U.value (j,x)) ∂μ) ≤ (∫ x, h.base x ∂μ)/(1-q) := by
  let r := Family.single p j
  have he : U.gauge r = fun x ↦ √(U.value (j,x)) := by
    ext x
    simp [Profile.gauge,Profile.avg,Profile.cell,r,Family.single]
  rw [← he]
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hlt).mul_const
    (∫ x, U.size x ∂μ)).const_add ((∫ x, h.base x ∂μ)/(1-q))
  rw [zero_mul,add_zero] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n ↦ h.iterate hq hlt n r)

end Rule

end Contract

end Paired
end
