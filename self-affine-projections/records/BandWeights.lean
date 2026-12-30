import PairEnergy

noncomputable section
namespace FlagRecovery.Records
open Finset

/-! The coarse spatial majorant of a piece before deletion is M. The
charge in the two-piece Cauchy bound is the geometric mean of M with
the surviving mass m. Near vertical coincidences need smallness only
for the latter. -/
namespace Band
variable {ι : Type*}

def weight (m M : ι → ℝ) (i : ι) : ℝ := √(m i) * √(M i)

theorem weight_nonneg (m M : ι → ℝ) (i : ι) : 0 ≤ weight m M i := by
  unfold weight
  positivity

theorem sum_charges (s : Finset ι) {m M : ι → ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hM : ∀ i ∈ s, 0 ≤ M i) :
    (∑ i ∈ s, weight m M i) ^ 2 ≤ (∑ i ∈ s, m i) * ∑ i ∈ s, M i := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(m i)) (fun i => √(M i))
  have h₁ : (∑ i ∈ s, (√(m i)) ^ 2) = ∑ i ∈ s, m i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hm i hi))
  have h₂ : (∑ i ∈ s, (√(M i)) ^ 2) = ∑ i ∈ s, M i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hM i hi))
  rw [h₁, h₂] at h
  exact h

theorem charge_le {m M : ι → ℝ} {i : ι}
    (hm : 0 ≤ m i) (bound : m i ≤ M i) : weight m M i ≤ M i := by
  have hM := hm.trans bound
  unfold weight
  calc
    _ ≤ √(M i) * √(M i) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt bound) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hM

theorem near_charge (s : Finset ι) {m M : ι → ℝ} {A D : ℝ}
    (hm : ∀ i ∈ s, 0 ≤ m i) (hM : ∀ i ∈ s, m i ≤ M i)
    (major : (∑ i ∈ s, M i) ≤ A) (vertical : (∑ i ∈ s, m i) ≤ A * D ^ 2)
    (hD : 0 ≤ D) :
    (∑ i ∈ s, weight m M i) ≤ A * D := by
  have h0 : ∀ i ∈ s, 0 ≤ M i := fun i hi => (hm i hi).trans (hM i hi)
  have hA := (sum_nonneg h0).trans major
  have h := sum_charges s hm h0
  have he := h.trans (mul_le_mul vertical major (sum_nonneg h0) (by positivity))
  have he' : (∑ i ∈ s, weight m M i) ^ 2 ≤ (A * D) ^ 2 := by
    convert he using 1
    ring
  nlinarith [mul_nonneg hA hD]

end Band

end FlagRecovery.Records
