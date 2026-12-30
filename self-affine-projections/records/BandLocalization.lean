import BandPairs

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Band
variable {ι : Type*}

/-- Only complete neighbouring pairs are frozen. The error of freezing is
charged to their combined mass. Charging it on all pairs would lose A. -/
theorem localize (s : Finset ι) (nb : ι → Finset ι) {m : ι → ℝ}
    (full fixed : ι → ι → ℝ) {A E F : ℝ}
    (hn : ∀ i ∈ s, nb i ⊆ s) (hm : ∀ i ∈ s, 0 ≤ m i)
    (budget : (∑ i ∈ s, m i) ≤ 1)
    (major : ∀ i ∈ s, (∑ j ∈ nb i, m j) ≤ A)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (far : ∀ i ∈ s, ∀ j ∈ s, j ∉ nb i → full i j ≤ F * m i * m j)
    (close : ∀ i ∈ s, ∀ j ∈ nb i, full i j ≤ fixed i j + E * m i * m j) :
    (∑ i ∈ s, ∑ j ∈ s, full i j) ≤
      (∑ i ∈ s, ∑ j ∈ nb i, fixed i j) + E * A + F := by
  classical
  have hr : ∀ i ∈ s, (∑ j ∈ s, full i j) ≤
      (∑ j ∈ nb i, fixed i j) + (E * A + F) * m i := by
    intro i hi
    have hmi := hm i hi
    have hw : (∑ j ∈ s \ nb i, m j) ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun j hj _ => hm j hj)).trans budget
    have non : (∑ j ∈ s \ nb i, full i j) ≤ F * m i := by
      calc
        _ ≤ ∑ j ∈ s \ nb i, F * m i * m j := by
          apply sum_le_sum
          intro j hj
          exact far i hi j (mem_sdiff.mp hj).1 (mem_sdiff.mp hj).2
        _ ≤ _ := by
          rw [← mul_sum]
          simpa using mul_le_mul_of_nonneg_left hw (mul_nonneg hF hmi)
    have loc := sum_le_sum (close i hi)
    rw [sum_add_distrib, ← mul_sum] at loc
    have err := mul_le_mul_of_nonneg_left (major i hi) (mul_nonneg hE hmi)
    rw [← sum_sdiff (hn i hi)]
    linarith
  apply (sum_le_sum hr).trans
  rw [sum_add_distrib, ← mul_sum, add_assoc]
  apply add_le_add le_rfl
  simpa using mul_le_mul_of_nonneg_left budget (show 0 ≤ E * A + F by positivity)

end Band
end FlagRecovery.Records
