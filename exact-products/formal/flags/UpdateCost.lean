import UpdatedLaw

/-! Relative entropy in the experiment with a refreshed continuation.
The cost of the coarse event is evaluated in the middle experiment.
Only the distribution of its conditional probability must be preserved.
-/

noncomputable section
namespace FlagRecovery.Posterior.Update
open MeasureTheory Real Set InformationTheory Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P M Q : Measure Ω}
  {A : Set Ω} {p q r : Ω → ℝ≥0∞}

def fee (P : Measure Ω) (f : Ω → ℝ≥0∞) := ∫ x, surprise f x ∂P

theorem same {P M : Measure Ω} (f : Ω → ℝ≥0∞) (mf : Measurable f)
    (eq : P.map f = M.map f) : fee P f = fee M f := by
  let g (u : ℝ≥0∞) : ℝ := -log u.toReal
  have mg : Measurable g := by unfold g; fun_prop
  change (∫ x, g (f x) ∂P) = ∫ x, g (f x) ∂M
  rw [← integral_map mf.aemeasurable mg.aestronglyMeasurable,
    ← integral_map (μ := M) mf.aemeasurable mg.aestronglyMeasurable,eq]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem cost (w : Update P M Q A p q r) (keep : P.map r = M.map r)
    (ip : Integrable (surprise p) P) (iq : Integrable (surprise q) P)
    (ir : Integrable (surprise r) P) :
    klDiv P Q ≠ ∞ ∧
    (klDiv P Q).toReal = fee P q - fee P p + fee M r := by
  have int : Integrable (llr P Q) P :=
    ((iq.sub ip).add ir).congr w.likelihood.symm
  refine ⟨klDiv_ne_top_iff.mpr ⟨w.comparison,int⟩,?_⟩
  rw [toReal_klDiv_of_measure_eq w.comparison (by simp),
    integral_congr_ae w.likelihood, integral_add (f := fun x => surprise q x - surprise p x) (iq.sub ip) ir,
    integral_sub iq ip,← same r w.mr keep]
  rfl

theorem event (w : Update P M Q A p q r) (keep : P.map r = M.map r)
    (ip : Integrable (surprise p) P) (iq : Integrable (surprise q) P)
    (ir : Integrable (surprise r) P) (E : Set Ω) (u : ℝ) :
    u * P.real E ≤ fee P q - fee P p + fee M r + exp u * Q.real E := by
  obtain ⟨fin,eq⟩ := w.cost keep ip iq ir
  rw [← eq]
  exact Posterior.event fin E u

end FlagRecovery.Posterior.Update
