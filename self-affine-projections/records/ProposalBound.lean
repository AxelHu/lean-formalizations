import ConditionalScore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Predict
open Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : ℕ → MeasurableSpace Ω}
  {p : ι → Ω → ℝ} {M : ℕ → ι → Ω → ℝ} {N : ℕ}

/-- A cell may be selected after seeing the whole path. The hypothesis on
its weight only requires a predictable prior with total expectation one. -/
theorem sample_bound (h : Calibrated μ F p M N) (U : Finset ι)
    (hp : ∀ i ∈ U, ∀ x, 0 ≤ p i x)
    (hM : ∀ n < N, ∀ i ∈ U, ∀ x, 0 ≤ M n i x)
    (hnorm : ∑ i ∈ U, (∫ x, p i x ∂μ) ≤ 1)
    (L : Ω → ι) (hL : ∀ x, L x ∈ U) (v : ℝ) :
    μ.real {x | Real.exp v ≤ stake p M N (L x) x} ≤ Real.exp (-v) := by
  let Z (x : Ω) := ∑ i ∈ U, stake p M N i x
  have hnon (x : Ω) (i : ι) (hi : i ∈ U) : 0 ≤ stake p M N i x := by
    exact mul_nonneg (hp i hi x)
      (prod_nonneg fun k hk => hM k (mem_range.mp hk) i hi x)
  have hsub : {x | Real.exp v ≤ stake p M N (L x) x} ⊆ {x | Real.exp v ≤ Z x} := by
    intro x hx
    exact le_trans hx (single_le_sum (f := fun i => stake p M N i x) (hnon x) (hL x))
  refine (measureReal_mono hsub).trans ?_
  have hint (i : ι) (_ : i ∈ U) := h.capital N le_rfl i
  have hz : Integrable Z μ := integrable_finset_sum U hint
  have hpos : 0 ≤ᵐ[μ] Z := ae_of_all _ fun x => sum_nonneg (hnon x)
  have hmark := mul_meas_ge_le_integral_of_nonneg hpos hz (Real.exp v)
  have hmean : (∫ x, Z x ∂μ) ≤ 1 := by
    unfold Z
    rw [integral_finset_sum U hint]
    simpa only [stake_mean h _ (le_refl N)] using hnorm
  apply le_of_mul_le_mul_left _ (Real.exp_pos v)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact hmark.trans hmean

theorem prediction (h : Calibrated μ F p M N) (U : Finset ι)
    (hp : ∀ i ∈ U, ∀ x, 0 ≤ p i x)
    (hM : ∀ n < N, ∀ i ∈ U, ∀ x, 0 < M n i x)
    (hnorm : ∑ i ∈ U, (∫ x, p i x ∂μ) ≤ 1)
    (L : Ω → ι) (hL : ∀ x, L x ∈ U) (v : ℝ) :
    μ.real {x | 0 < p (L x) x ∧ -Real.log (p (L x) x) <
      (∑ k ∈ range N, Real.log (M k (L x) x)) - v} ≤ Real.exp (-v) := by
  refine (measureReal_mono ?_).trans
    (sample_bound h U hp (fun k hk i hi x => (hM k hk i hi x).le) hnorm L hL v)
  rintro x ⟨hx, hlt⟩
  change Real.exp v ≤ stake p M N (L x) x
  have hv : v ≤ Real.log (p (L x) x) + ∑ k ∈ range N, Real.log (M k (L x) x) := by
    linarith
  refine (Real.exp_le_exp.mpr hv).trans ?_
  rw [Real.exp_add, Real.exp_log hx, Real.exp_sum]
  unfold stake
  apply le_of_eq
  congr 1
  exact prod_congr rfl fun k hk => Real.exp_log (hM k (mem_range.mp hk) (L x) (hL x) x)

end Predict
end FlagRecovery.Records
