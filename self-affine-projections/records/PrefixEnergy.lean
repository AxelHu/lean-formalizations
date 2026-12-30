import PairEnergy

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response
open Finset

variable {ι β Ω : Type*}

/-- A level indexes a partition of the leaves. The cost is the
absolute integrated correlation bound at that level. -/
structure Levels (ι β : Type*) where
  n : ℕ
  code : ℕ → ι → β
  fee : ℕ → ι → ℝ
  nonneg : ∀ k i, 0 ≤ fee k i

namespace Levels

variable (L : Levels ι β) [DecidableEq β] (s : Finset ι) (p : ι → ℝ)

def group (k : ℕ) (i : ι) : Finset ι :=
  s.filter fun j => L.code k j = L.code k i

def weight (k : ℕ) (i : ι) : ℝ := ∑ j ∈ L.group s k i, p j

def worst (i : ι) : ℝ :=
  (range (L.n + 1)).sup' nonempty_range_add_one fun k => L.fee k i * L.weight s p k i

def kernel (i j : ι) : ℝ :=
  ∑ k ∈ range (L.n+1), if L.code k j = L.code k i then L.fee k i else 0

theorem kernel_nn (i j : ι) : 0 ≤ L.kernel i j := by
  unfold kernel
  apply sum_nonneg
  intro k _
  split
  · exact L.nonneg k i
  · exact le_rfl

theorem kernel_at {i j : ι} {k : ℕ} (hk : k ≤ L.n)
    (he : L.code k j = L.code k i) : L.fee k i ≤ L.kernel i j := by
  have h := single_le_sum (f := fun t =>
      if L.code t j = L.code t i then L.fee t i else 0)
    (s := range (L.n+1))
    (fun t _ => ite_nonneg (L.nonneg t i) le_rfl)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  simpa only [kernel, if_pos he] using h

theorem weighted_row (i : ι) :
    ∑ j ∈ s, p j * L.kernel i j =
      ∑ k ∈ range (L.n+1), L.fee k i * L.weight s p k i := by
  unfold kernel
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold weight group
  rw [sum_filter, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> ring

theorem row_bound (E : Finset ι) (he : E ⊆ s) (hp : ∀ i ∈ s, 0 ≤ p i) (i : ι) :
    ∑ j ∈ E, p j * L.kernel i j ≤ (L.n+1:ℝ) * L.worst s p i := by
  refine (sum_le_sum_of_subset_of_nonneg he
    (fun j hj _ => mul_nonneg (hp j hj) (L.kernel_nn i j))).trans ?_
  rw [weighted_row]
  have h := sum_le_card_nsmul (range (L.n+1)) (fun k => L.fee k i * L.weight s p k i)
    (L.worst s p i) (fun _ hk => le_sup' (fun k => L.fee k i * L.weight s p k i) hk)
  rw [card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem group_energy (E : Finset ι) (he : E ⊆ s) (hp : ∀ i ∈ s, 0 ≤ p i)
    {z : ι → ℂ} {f : ι → Ω → ℝ}
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ∃ k ≤ L.n, L.code k j = L.code k i ∧
       |∫ x, f i x * f j x ∂μ| ≤ L.fee k i) :
    (∫ x, ‖mix E z f x‖ ^ 2 ∂μ) ≤
      (L.n+1:ℝ) * ∑ i ∈ E, p i * L.worst s p i := by
  have upper : ∀ i ∈ E, ∀ j ∈ E, |∫ x, f i x * f j x ∂μ| ≤ L.kernel i j := by
    intro i hi j hj
    obtain ⟨k, hk, h, hcost⟩ := pair i (he hi) j (he hj)
    exact hcost.trans (L.kernel_at hk h)
  refine (energy_upper E (fun i hi j hj => hint i (he hi) j (he hj))
    (fun i hi => hz i (he hi)) upper).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ = p i * ∑ j ∈ E, p j * L.kernel i j := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ p i * ((L.n+1:ℝ) * L.worst s p i) :=
      mul_le_mul_of_nonneg_left (L.row_bound s p E he hp i) (hp i (he hi))
    _ = _ := by ring

end Levels
end Response
end FlagRecovery.Records
