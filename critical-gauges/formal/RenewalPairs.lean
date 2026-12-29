import RenewalLoss

/-! Any pair of positive atoms in the same coarse fibre and in distinct
fine fibres gives an explicit lower bound for the gap in entropies. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal.Report

variable {Ω I J : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Countable I]
    {X : Report Ω I} {Y : Report Ω J}

theorem pair_lower (c : FiniteCost μ X) (d : FiniteCost μ Y)
    (refines : ∀ x y, X x = X y → Y x = Y y)
    {v w : Ω} (a : 0 < μ.real {v}) (b : 0 < μ.real {w})
    (dist : X v ≠ X w) (eq : Y v = Y w) :
    charge (μ.real {v}) (μ.real {w}) ≤ H μ X - H μ Y := by
  have pos (x : Ω) (h : 0 < μ.real {x}) : 0 < mass μ X (X x) :=
    h.trans_le (measureReal_mono (show ({x} : Set Ω) ⊆ X.fibre (X x) from
      singleton_subset_iff.mpr rfl))
  have low : mass μ X (X v) + mass μ X (X w) ≤ mass μ Y (Y v) := by
    have sub : X.fibre (X v) ∪ X.fibre (X w) ⊆ Y.fibre (Y v) := by
      intro x hx
      rcases hx with u|z
      · exact refines x v u
      · exact (refines x w z).trans eq.symm
    unfold mass
    rw [← measureReal_union (X.separate dist) (X.fibre_m (X w))]
    exact measureReal_mono sub
  let D := fun z => info μ X z - info μ Y z
  have signal : charge (μ.real {v}) (μ.real {w}) ≤ μ.real {v} * D v + μ.real {w} * D w := by
    unfold D info
    rw [← eq]
    exact charge_le a b (pos v a) (pos w b) low
  have ne : v ≠ w := fun e => dist (congrArg X e)
  have il := (integrable_const (μ := μ) (D v)).indicator (measurableSet_singleton v)
  have ir := (integrable_const (μ := μ) (D w)).indicator (measurableSet_singleton w)
  have le : ∀ᵐ z ∂μ, ({v} : Set Ω).indicator (fun _ => D v) z +
      ({w} : Set Ω).indicator (fun _ => D w) z ≤ D z := by
    filter_upwards [live μ X] with z hz
    by_cases u : z = v
    · subst z
      simp [ne]
    by_cases y : z = w
    · subst z
      simp [ne.symm]
    have sub : X.fibre (X z) ⊆ Y.fibre (Y z) := fun _ e => refines _ _ e
    have h : 0 ≤ D z := sub_nonneg.mpr (bits_le hz (measureReal_mono sub))
    simp only [indicator_of_notMem (show z ∉ ({v} : Set Ω) from u),
      indicator_of_notMem (show z ∉ ({w} : Set Ω) from y),add_zero]
    exact h
  have id : Integrable D μ := Integrable.sub c d
  have upper := integral_mono_ae (il.add ir) id le
  simp only [Pi.add_apply] at upper
  rw [integral_add il ir,integral_indicator_const _ (measurableSet_singleton v),
    integral_indicator_const _ (measurableSet_singleton w),smul_eq_mul,smul_eq_mul] at upper
  have e : (∫ z, D z ∂μ) = H μ X - H μ Y := integral_sub c d
  exact signal.trans (upper.trans_eq e)

end Renewal.Report
end
