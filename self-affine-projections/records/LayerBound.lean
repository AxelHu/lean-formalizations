import BetweenMoments

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response.Levels
open Finset

variable {ι β Ω : Type*} [DecidableEq β] [MeasurableSpace Ω] {μ : Measure Ω}

theorem layer (L : Levels ι β) (s : Finset ι) (p : ι → ℝ)
    (E : Finset ι) (he : E ⊆ s) (hp : ∀ i ∈ s, 0 ≤ p i)
    {z : ι → ℂ} {f : ι → Ω → ℝ} {A R t : ℝ}
    (h0 : ∀ i ∈ s, Integrable (f i) μ)
    (h1 : ∀ i ∈ s, (∫ x, |f i x| ∂μ) ≤ A)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, ∃ k ≤ L.n, L.code k j = L.code k i ∧
       |∫ x, f i x * f j x ∂μ| ≤ L.fee k i)
    (hA : 0 ≤ A) (hR : 0 < R) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (band : ∀ i ∈ E, R ≤ L.worst s p i ∧ L.worst s p i ≤ 2*R) :
    (∫ x, ‖mix E z f x‖ ^ t ∂μ) ≤
      (A + 2*(L.n+1:ℝ)) * ∑ i ∈ E, p i * L.worst s p i ^ (t-1) := by
  have hi1 : ∀ i ∈ E, Integrable (f i) μ := fun i h => h0 i (he h)
  have hi2 : ∀ i ∈ E, ∀ j ∈ E, Integrable (fun x => f i x * f j x) μ :=
    fun i hi j hj => h2 i (he hi) j (he hj)
  have short := mix_one E (fun i h => hz i (he h)) hi1 (fun i h => h1 i (he h))
  have long : (∫ x, ‖mix E z f x‖ ^ 2 ∂μ) ≤
      (2*(L.n+1:ℝ) * ∑ i ∈ E, p i) * R := by
    refine (L.group_energy s p E he hp h2 hz pair).trans ?_
    calc
      _ ≤ (L.n+1:ℝ) * ∑ i ∈ E, p i * (2*R) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun i h => mul_le_mul_of_nonneg_left (band i h).2 (hp i (he h)))
          (by positivity)
      _ = _ := by rw [← Finset.sum_mul]; ring
  refine (interpolate (mix_norm_integrable E z hi1) (energy_integrable E z f hi2)
    short long hR ht ht').trans ?_
  rw [← add_mul, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply sum_le_sum
  intro i h
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hR.le (band i h).1 (sub_nonneg.mpr ht)) (hp i (he h))

theorem moment_tree (L : Levels ι β) (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) {t : ℝ} :
    ∑ i ∈ s, p i * L.worst s p i ^ (t-1) ≤
      ∑ k ∈ range (L.n+1), ∑ i ∈ s, p i *
         (L.fee k i * L.weight s p k i) ^ (t-1) := by
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨k, hk, h⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := L.n))
    (fun j => L.fee j i * L.weight s p j i)
  unfold worst
  rw [h]
  apply single_le_sum _ hk
  intro j _
  have hw : 0 ≤ L.weight s p j i :=
    sum_nonneg (fun a ha => hp a (mem_filter.mp ha).1)
  exact mul_nonneg (hp i hi) (Real.rpow_nonneg (mul_nonneg (L.nonneg j i) hw) _)

end Response.Levels
end FlagRecovery.Records
