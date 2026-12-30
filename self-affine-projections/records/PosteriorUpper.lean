import Posterior

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Posterior
open Finset
variable {Y ι κ : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem cancel {cell pair g f a h R : ℝ}
    (hp : 0 ≤ cell) (hq : 0 ≤ pair) (hh : 0 < h) (hR : 0 < R)
    (hc : a * h ≤ R * pair) (hd : f ≤ R * a)
    (large : R ^ 3 * cell ≤ h * g) :
    cell * f ≤ R⁻¹ * pair * g := by
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hR]
  apply le_of_mul_le_mul_left _ hh
  calc
    _ ≤ h * (cell * (R * a) * R) := by gcongr
    _ = cell * R ^ 2 * (a * h) := by ring
    _ ≤ cell * R ^ 2 * (R * pair) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = R ^ 3 * cell * pair := by ring
    _ ≤ h * g * pair := mul_le_mul_of_nonneg_right large hq
    _ = _ := by ring

/-- The reference measure ν can be the output law. Then g is the
posterior probability of a cell and f the posterior joint probability.
Use h equal to the cell side to the power r, a equal to the prefix
probability divided by its projected volume, and R equal to exp u. -/
theorem upper (V : Finset ι) (Q : Finset κ) {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (a : ι → ℝ) (f : ι → κ → Y → ℝ) (g : κ → Y → ℝ)
    (B : ι → κ → Set Y) (hm : ∀ i ∈ V, ∀ j ∈ Q, MeasurableSet (B i j))
    (hf : ∀ i ∈ V, ∀ j ∈ Q, Integrable (f i j) ν)
    (hg : ∀ j ∈ Q, Integrable (g j) ν)
    (hn : ∀ i ∈ V, ∀ j ∈ Q, ∀ y, 0 ≤ f i j y)
    (hs : ∀ i ∈ V, ∀ j ∈ Q, ∀ y, f i j y ≤ g j y)
    (mass : (∑ i ∈ V, ∑ j ∈ Q, ∫ z, f i j z ∂ν) ≤ 1)
    (good : ∀ i ∈ V, ∀ j ∈ Q, ∀ y ∈ B i j,
      a i * h ≤ R * (∫ z, f i j z ∂ν) ∧ f i j y ≤ R * a i ∧
      R ^ 3 * (∫ z, g j z ∂ν) ≤ h * g j y) :
    (∑ i ∈ V, ∑ j ∈ Q, ∫ y in B i j, f i j y ∂ν) ≤ R⁻¹ := by
  refine table V Q (inv_nonneg.mpr hR.le) f g B hm hf hg hn hs mass ?_
  intro i hi j hj y hy
  obtain ⟨h₁, h₂, h₃⟩ := good i hi j hj y hy
  exact cancel (integral_nonneg (fun z => (hn i hi j hj z).trans (hs i hi j hj z)))
    (integral_nonneg (hn i hi j hj)) hh hR h₁ h₂ h₃

theorem thin_cells (V : Finset ι) (bad : ι → Finset κ) {R : ℝ}
    (hR : 0 < R) (w t : ι → ℝ) (p : ι → κ → ℝ)
    (budget : (∑ i ∈ V, w i) ≤ 1)
    (count : ∀ i ∈ V, (bad i).card * t i ≤ w i)
    (light : ∀ i ∈ V, ∀ j ∈ bad i, R * p i j ≤ t i) :
    (∑ i ∈ V, ∑ j ∈ bad i, p i j) ≤ R⁻¹ := by
  rw [← one_div, le_div_iff₀ hR, mul_comm, mul_sum]
  refine le_trans ?_ budget
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  refine (sum_le_sum (light i hi)).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using count i hi

end Posterior

end FlagRecovery.Records
