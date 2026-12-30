import UpdateCost

/-! Transfer of a test after replacing two conditional distributions.
The comparison costs can be estimated separately. The two event laws
need not be defined by atomic words or finite variables. -/

noncomputable section
namespace FlagRecovery.Posterior.Update
open MeasureTheory Real Set InformationTheory Filter
open scoped ENNReal Topology

theorem replaced {Ω : Type*} [MeasurableSpace Ω]
    {P M Q : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)]
    {A : ℕ → Set Ω} {p q r : ℕ → Ω → ℝ≥0∞}
    (w : ∀ n, Update (P n) (M n) (Q n) (A n) (p n) (q n) (r n))
    (keep : ∀ n, (P n).map (r n) = (M n).map (r n))
    (ip : ∀ n, Integrable (surprise (p n)) (P n))
    (iq : ∀ n, Integrable (surprise (q n)) (P n))
    (ir : ∀ n, Integrable (surprise (r n)) (P n))
    (fine : Tendsto (fun n : ℕ => (fee (P n) (q n) - fee (P n) (p n)) / (n:ℝ))
      atTop (𝓝 0))
    (coarse : Tendsto (fun n : ℕ => fee (M n) (r n) / (n:ℝ)) atTop (𝓝 0))
    (E : ℕ → Set Ω) {a : ℝ} (ap : 0 < a)
    (rare : ∀ᶠ n in atTop, (Q n).real (E n) ≤ exp (-(a * n))) :
    Tendsto (fun n => (P n).real (E n)) atTop (𝓝 0) := by
  have eq := fun n => (w n).cost (keep n) (ip n) (iq n) (ir n)
  apply rare_event E ap (Eventually.of_forall fun n => (eq n).1) _ rare
  have small := fine.add coarse
  rw [zero_add] at small
  refine small.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [(eq n).2, add_div]

end FlagRecovery.Posterior.Update
