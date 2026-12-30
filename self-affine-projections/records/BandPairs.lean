import BandWeights

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Band
variable {ι : Type*}

theorem row (s : Finset ι) {near : ι → Prop} [DecidablePred near]
    {m M b : ι → ℝ} {A D F : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hM : ∀ i ∈ s, m i ≤ M i)
    (major : (∑ i ∈ s, M i) ≤ A)
    (vertical : (∑ i ∈ s with near i, m i) ≤ A * D ^ 2)
    (hD : 0 ≤ D) (hF : 0 ≤ F)
    (close : ∀ j ∈ s, near j → b j ≤ weight m M j)
    (away : ∀ j ∈ s, ¬ near j → b j ≤ F * weight m M j) :
    (∑ j ∈ s, b j) ≤ A * (D + F) := by
  have h := filter_subset near s
  have hM0 : ∀ i ∈ s, 0 ≤ M i := fun i hi => (hm i hi).trans (hM i hi)
  have hsub := sum_le_sum_of_subset_of_nonneg h
    (fun j hj _ => hM0 j hj)
  have hcharge := near_charge (s.filter near) (fun i hi => hm i (h hi))
    (fun i hi => hM i (h hi)) (hsub.trans major) vertical hD
  have all : (∑ j ∈ s, weight m M j) ≤ A :=
    (sum_le_sum (fun j hj => charge_le (hm j hj) (hM j hj))).trans major
  calc
    _ ≤ ∑ j ∈ s, ((if near j then weight m M j else 0) + F * weight m M j) := by
      apply sum_le_sum
      intro j hj
      by_cases hn : near j
      · rw [if_pos hn]
        exact (close j hj hn).trans (le_add_of_nonneg_right
          (mul_nonneg hF (weight_nonneg m M j)))
      · rw [if_neg hn, zero_add]
        exact away j hj hn
    _ = (∑ j ∈ s.filter near, weight m M j) + F * ∑ j ∈ s, weight m M j := by
      rw [sum_add_distrib, ← sum_filter, ← mul_sum]
    _ ≤ A * D + F * A := add_le_add hcharge (mul_le_mul_of_nonneg_left all hF)
    _ = _ := by ring

/-- The neighbour sets are already combined in this statement. A is the
bound on their total coarse mass. D² is the conditional mass saving in the
next coordinate, F the oscillatory gain away from that diagonal. -/
theorem pair_sum (s : Finset ι) (nb : ι → Finset ι)
    {near : ι → ι → Prop} [DecidableRel near] {m M : ι → ℝ}
    (b : ι → ι → ℝ) {A D F L : ℝ}
    (hn : ∀ i ∈ s, nb i ⊆ s) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hM : ∀ i ∈ s, m i ≤ M i) (budget : (∑ i ∈ s, M i) ≤ 1)
    (major : ∀ i ∈ s, (∑ j ∈ nb i, M j) ≤ A)
    (vertical : ∀ i ∈ s, (∑ j ∈ nb i with near i j, m j) ≤ A * D ^ 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (close : ∀ i ∈ s, ∀ j ∈ nb i, near i j → b i j ≤ weight m M j)
    (away : ∀ i ∈ s, ∀ j ∈ nb i, ¬ near i j → b i j ≤ F * weight m M j) :
    (∑ i ∈ s, ∑ j ∈ nb i, L * weight m M i * b i j) ≤ L * A * (D + F) := by
  have all : (∑ i ∈ s, weight m M i) ≤ 1 :=
    (sum_le_sum (fun i hi => charge_le (hm i hi) (hM i hi))).trans budget
  calc
    _ ≤ ∑ i ∈ s, L * weight m M i * (A * (D + F)) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (weight_nonneg m M i))
      exact row (nb i) (near := near i) (fun j hj => hm j (hn i hi hj))
        (fun j hj => hM j (hn i hi hj)) (major i hi) (vertical i hi)
          hD hF (close i hi) (away i hi)
    _ = L * (∑ i ∈ s, weight m M i) * (A * (D + F)) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ L * 1 * (A * (D + F)) := by gcongr
    _ = _ := by ring

end Band

end FlagRecovery.Records
