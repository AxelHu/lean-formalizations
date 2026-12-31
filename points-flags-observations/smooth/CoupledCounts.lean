import PairCounts

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Counts
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℕ → Set X} {B : ℕ → Set Y} {π : Y → X}

def differs (π : Y → X) (A : ℕ → Set X) (B : ℕ → Set Y) (n : ℕ) :=
  ((π ⁻¹' A n) \ B n) ∪ (B n \ (π ⁻¹' A n))

def errors (ν : Measure Y) (π : Y → X) (A : ℕ → Set X) (B : ℕ → Set Y) (I : Finset ℕ) :=
  ∑ n ∈ I, ν.real (differs π A B n)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem compare_sum (I : Finset ℕ) (y : Y) {z : ℝ} (hz : 0 ≤ z) :
    ‖z * sum A I (π y) - 1‖ ≤ ‖z * sum B I y - 1‖ + z * sum (differs π A B) I y := by
  have h : ‖sum A I (π y) - sum B I y‖ ≤ sum (differs π A B) I y := by
    unfold sum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    by_cases ha : π y ∈ A n <;> by_cases hb : y ∈ B n <;> simp [differs,ha,hb]
  have h₁ := norm_add_le (z * sum B I y - 1) (z * (sum A I (π y) - sum B I y))
  rw [show z * sum B I y - 1 + z * (sum A I (π y) - sum B I y) =
    z * sum A I (π y) - 1 by ring,norm_mul,Real.norm_eq_abs z, abs_of_nonneg hz] at h₁
  exact h₁.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hz))

theorem comparison (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hp : MeasurePreserving π ν μ) (I : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ x, ‖z * sum A I x - 1‖ ∂μ) ≤
      (∫ y, ‖z * sum B I y - 1‖ ∂ν) + z * errors ν π A B I := by
  have hm (n) : MeasurableSet (differs π A B n) := by
    have h := hp.measurable (hA n)
    exact (h.diff (hB n)).union ((hB n).diff h)
  let f : X → ℝ := fun x => ‖z * sum A I x - 1‖
  have hi : Integrable f μ := (((integrable_sum hA I).const_mul z).sub
    (integrable_const _)).norm
  have hj := (((integrable_sum (μ := ν) hB I).const_mul z).sub
    (integrable_const (1 : ℝ))).norm
  have hk := (integrable_sum (μ := ν) hm I).const_mul z
  have he : ∫ x, f x ∂μ = ∫ y, f (π y) ∂ν := by
    rw [← hp.map_eq]
    exact integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  refine he.trans_le ((integral_mono ((hp.integrable_comp hi.aestronglyMeasurable).mpr hi)
    (hj.add hk) (fun y => compare_sum I y hz)).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hj hk,integral_const_mul,integral_sum hm]
  rfl

end Counts
end FlagRecovery.Smooth
