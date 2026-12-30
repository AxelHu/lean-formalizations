import PrefixMoments

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response.Levels
open Finset
variable {ι β κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [DecidableEq β] [DecidableEq κ]

/-- The projection matrix is recorded through its volume V at every prefix.
At level k the absolute charge is a k divided by this volume. In the paper,
a k is a fixed multiple of λ^(n-k), including the diagonal case k = n. -/
theorem moment_increment (L : Levels ι β) (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) {z : ι → ℂ} {f : ι → Ω → ℝ} {A t : ℝ}
    (h0 : ∀ i ∈ s, Integrable (f i) μ)
    (h1 : ∀ i ∈ s, (∫ x, |f i x| ∂μ) ≤ A)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ∃ k ≤ L.n, L.code k j = L.code k i ∧
       |∫ x, f i x * f j x ∂μ| ≤ L.fee k i)
    (hA : 0 ≤ A) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (B : Finset κ) (g : ι → κ) (R : κ → ℝ) (hm : ∀ i ∈ s, g i ∈ B)
    (hR : ∀ b ∈ B, 0 < R b)
    (band : ∀ i ∈ s, R (g i) ≤ L.worst s p i ∧ L.worst s p i ≤ 2*R (g i))
    (V : ℕ → β → ℝ) (a : ℕ → ℝ)
    (vol : ∀ k ≤ L.n, ∀ v ∈ s.image (L.code k), 0 < V k v)
    (ha : ∀ k ≤ L.n, 0 ≤ a k)
    (charge : ∀ k ≤ L.n, ∀ i ∈ s, L.fee k i = a k / V k (L.code k i)) :
    (∫ x, ‖mix s z f x‖ ^ t ∂μ) ≤ (B.card:ℝ) ^ (t-1) *
      ((A + 2*(L.n+1:ℝ)) *
       ∑ k ∈ range (L.n+1), a k ^ (t-1) * L.volumeMoment s p V t k) := by
  refine le_trans (L.grouped s p (fun i hi => (hp i hi).le)
    h0 h1 h2 hz pair hA ht ht' B g R hm hR band) (le_of_eq ?_)
  congr 2
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  exact L.level_moment s k hp V t (vol k h) (ha k h) (charge k h)

omit [DecidableEq β] [DecidableEq κ] in
theorem decay_cost {n : ℕ} {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C)
    {U : ℕ → ℝ} (decay : ∀ k ≤ n, U k ≤ C * y ^ k) :
    ∑ k ∈ range (n + 1), x ^ (n-k) * U k ≤
      (n+1:ℝ) * C * (max x y) ^ n := by
  calc
    _ ≤ ∑ _k ∈ range (n + 1), C * (max x y) ^ n := by
      apply sum_le_sum
      intro k hk
      have h := Nat.le_of_lt_succ (mem_range.mp hk)
      refine (mul_le_mul_of_nonneg_left (decay k h) (pow_nonneg hx _)).trans ?_
      calc
        _ ≤ (max x y) ^ (n-k) * (C * (max x y) ^ k) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
        _ = _ := by
          rw [← mul_assoc, mul_comm _ C, mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, mul_assoc]

end Response.Levels

end FlagRecovery.Records
