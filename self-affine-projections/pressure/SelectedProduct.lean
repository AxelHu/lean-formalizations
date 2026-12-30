import Sampling

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Sample


variable {Ω C R : Type*} [Fintype Ω] [NormedField R]
  {P : Law Ω} {letter : Ω → ℕ → C}

/-- Use only selected independent factors in mean. The remaining factors
    are bounded before integrating, even when their windows overlap. -/
theorem selected_product (hp : Independent P letter)
    (s t : Finset ℕ) (windows : ℕ → Finset ℕ) (f : ℕ → Ω → R)
    (cost : ℕ → ℝ) (exponent : ℕ → ℕ) (r : ℝ)
    (sub : t ⊆ s)
    (hd : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (windows i) (windows j))
    (hread : ∀ i ∈ t, Reads letter (windows i) (f i))
    (hc : ∀ i ∈ s, 0 ≤ cost i)
    (hs : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ cost i)
    (ht : ∀ i ∈ t, l1 P (f i) ≤ cost i * r ^ exponent i) :
    l1 P (fun x => ∏ i ∈ s, f i x) ≤
      (∏ i ∈ s, cost i) * r ^ (∑ i ∈ t, exponent i) := by
  let g := fun i x => ‖f i x‖
  have gh : ∀ i ∈ t, Reads letter (windows i) (g i) :=
    fun i hi x y h => congrArg norm (hread i hi _ _ h)
  have sc : 0 ≤ ∏ i ∈ s \ t, cost i :=
    prod_nonneg fun i hi => hc i (mem_sdiff.mp hi).1
  calc
    _ ≤ avg P (fun x => (∏ i ∈ s \ t, cost i) * ∏ i ∈ t, g i x) := by
      apply avg_le
      intro x
      rw [norm_prod, ← prod_sdiff sub]
      exact mul_le_mul_of_nonneg_right (prod_le_prod
        (fun _ _ => norm_nonneg _) (fun i hi => hs i (mem_sdiff.mp hi).1 x))
        (prod_nonneg fun _ _ => norm_nonneg _)
    _ = (∏ i ∈ s \ t, cost i) * ∏ i ∈ t, avg P (g i) := by
      rw [avg_mul, independent_prod P hp t windows g hd gh]
    _ ≤ (∏ i ∈ s \ t, cost i) * ∏ i ∈ t, cost i * r ^ exponent i :=
      mul_le_mul_of_nonneg_left
        (prod_le_prod (fun i _ => l1_nonneg P (f i)) ht) sc
    _ = _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_assoc, prod_sdiff sub]

end Sample

end FlagRecovery.Pressure
