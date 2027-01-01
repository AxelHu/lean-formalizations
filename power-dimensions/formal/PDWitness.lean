import PDRepeated

/-! # Two independent positive events, with a full joint constraint -/


open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section

namespace ProductRates

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty ι] in
theorem copy_with_witness {ρ : Measure Z} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Set Z} {A : Set (X × Y)} {B : Set (Z × (ι → Y))}
    {C : Set (Z × X × (ι → Y))}
    (hp : ρ P ≠ 0) (ha : MeasurableSet A) (hm : (μ.prod ν) A ≠ 0)
    (hb : (ρ.prod (copies ι ν)) Bᶜ = 0)
    (h : ∀ z x y, z ∈ P → (∀ i, (x,y i) ∈ A) → (z,y) ∈ B → (z,x,y) ∈ C) :
    (ρ.prod (μ.prod (copies ι ν))) C ≠ 0 := by
  letI : IsProbabilityMeasure (copies ι ν) := by unfold copies; infer_instance
  intro hz
  apply hp
  suffices hs : ∀ᵐ z ∂ρ, z ∉ P by
    simpa only [ae_iff, not_not, setOf_mem_eq] using hs
  filter_upwards [Measure.measure_ae_null_of_prod_null hb,
    Measure.measure_ae_null_of_prod_null hz] with z hbz hcz hzp
  have hz' : copies ι ν (Prod.mk z ⁻¹' B)ᶜ = 0 := hbz
  exact copy_many ha hm hz' (fun x y hxy hzy => h z x y hzp hxy hzy) hcz

theorem witness_mul (s p t : ℝ≥0) (k : ℕ) (hk : 0 < k) :
    (↑(s + p / k + t * share k) : ℝ) * k =
      ((s : ℝ) * k + p) + (t : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  rw [share_mul _ _ _ hk]
  have hn : (k : ℝ) ≠ 0 := by positivity
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, add_mul, div_mul_cancel₀ _ hn]

theorem witness_bound (d a R : ℝ≥0∞) (b : ι → ℝ≥0∞) (s p t : ℝ≥0)
    (hp : d ≤ R ^ (p : ℝ)) (ha : ∀ i, a * b i ≤ R ^ (s : ℝ))
    (hb : d * (∏ i, b i) ≤ R ^ (t : ℝ)) :
    d * (a * ∏ i, b i) ≤ R ^ (↑(s + p / Fintype.card ι + t * share (Fintype.card ι)) : ℝ) := by
  let k := Fintype.card ι
  have hk : 0 < k := Fintype.card_pos
  have hprod : (∏ i, a * b i) ≤ ∏ _ : ι, R ^ (s : ℝ) :=
    Finset.prod_le_prod' fun i _ => ha i
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at hprod
  apply (ENNReal.rpow_le_rpow_iff (show 0 < (k : ℝ) by positivity)).mp
  rw [ENNReal.rpow_natCast, ← ENNReal.rpow_mul, witness_mul _ _ _ _ hk,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    ENNReal.rpow_mul_natCast, ENNReal.rpow_mul_natCast]
  have he : (d * (a * ∏ i, b i)) ^ k =
      (a ^ k * ∏ i, b i) * d * (d * ∏ i, b i) ^ (k-1) := by
    rw [show d * (a * ∏ i, b i) = a * (d * ∏ i, b i) by ac_rfl, mul_pow]
    have he' : (d * ∏ i, b i)^k = (d * ∏ i, b i) * (d * ∏ i, b i)^(k-1) := by
      conv_lhs => rw [← Nat.add_sub_cancel' (show 1 ≤ k from hk)]
      rw [pow_add, pow_one]
    rw [he']
    ac_rfl
  exact le_trans he.le (mul_le_mul' (mul_le_mul' hprod hp) (pow_le_pow_left' hb _))

end ProductRates
