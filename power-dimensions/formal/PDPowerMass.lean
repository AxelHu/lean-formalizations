import PDThird
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The mass inequalities for copying one factor any finite number of times -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {ι : Type*} [Fintype ι]

def copies (ι : Type*) [Fintype ι] {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) : Measure (ι → Z) :=
  Measure.pi (fun _ : ι => ν)

omit [MetricSpace X] [MetricSpace Y] in
theorem copy_many {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    {A : Set (X × Y)} {B : Set (ι → Y)} {C : Set (X × (ι → Y))}
    (ha : MeasurableSet A) (hm : (μ.prod ν) A ≠ 0) (hb : copies ι ν Bᶜ = 0)
    (h : ∀ x y, (∀ i, (x,y i) ∈ A) → y ∈ B → (x,y) ∈ C) :
    (μ.prod (copies ι ν)) C ≠ 0 := by
  unfold copies at *
  intro hz
  apply hm
  apply Measure.measure_prod_null_of_ae_null ha
  filter_upwards [Measure.measure_ae_null_of_prod_null hz] with x hx
  let T := Prod.mk x ⁻¹' A
  have hs : (univ.pi (fun _ : ι => T)) \ Bᶜ ⊆ Prod.mk x ⁻¹' C := by
    intro y hy
    exact h x y (mem_univ_pi.mp hy.1) (not_not.mp hy.2)
  have hk : Measure.pi (fun _ : ι => ν) ((univ.pi fun _ : ι => T) \ Bᶜ) = 0 :=
    measure_mono_null hs hx
  rw [measure_diff_null hb, Measure.pi_pi] at hk
  by_contra hne
  exact (Finset.prod_ne_zero_iff.mpr fun _ _ => hne) hk

/-- The coefficient (k-1)/k, encoded with truncated subtraction in ℕ. -/
def share (k : ℕ) : ℝ≥0 := ((k - 1 : ℕ) : ℝ≥0) / k

theorem share_mul (s t : ℝ≥0) (k : ℕ) (hk : 0 < k) :
    (↑(s + t * share k) : ℝ) * k =
      (s : ℝ) * k + (t : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  unfold share
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
  have hn : (k : ℝ) ≠ 0 := by positivity
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn]

theorem many_bound [Nonempty ι] (a R : ℝ≥0∞) (b : ι → ℝ≥0∞) (s t : ℝ≥0)
    (ha : ∀ i, a * b i ≤ R ^ (s : ℝ)) (hb : (∏ i, b i) ≤ R ^ (t : ℝ)) :
    a * (∏ i, b i) ≤ R ^ (↑(s + t * share (Fintype.card ι)) : ℝ) := by
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  have hprod : (∏ i, a * b i) ≤ ∏ _ : ι, R ^ (s : ℝ) :=
    Finset.prod_le_prod' fun i _ => ha i
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at hprod
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (k : ℝ) by positivity)).mp
  rw [ENNReal.rpow_natCast, ← ENNReal.rpow_mul, share_mul _ _ _ hk,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    ENNReal.rpow_mul_natCast, ENNReal.rpow_mul_natCast, mul_pow]
  have he : (∏ i, b i)^k = (∏ i, b i) * (∏ i, b i)^(k-1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' (show 1 ≤ k from hk)]
    rw [pow_add, pow_one]
  rw [he, ← mul_assoc]
  exact mul_le_mul' hprod (pow_le_pow_left' hb _)

end ProductRates
