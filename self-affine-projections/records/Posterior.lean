import BandIntegral

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

/-! The sampled label V competes with an unrestricted number of other
prefixes. The conditional cost concerns only its posterior at the point
being sampled. The reference measure on the observation space need not
be Lebesgue measure. -/
namespace Posterior
open Finset
variable {Y ι κ : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem one_loss {u v : Y → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hu : Integrable u ν) (hv : Integrable v ν)
    (hn : ∀ y, 0 ≤ u y) (hs : ∀ y, u y ≤ v y)
    (B : Set Y) (hB : MeasurableSet B)
    (loss : ∀ y ∈ B, (∫ z, v z ∂ν) * u y ≤ δ * (∫ z, u z ∂ν) * v y) :
    (∫ y in B, u y ∂ν) ≤ δ * ∫ z, u z ∂ν := by
  have h₀ := integral_nonneg (μ := ν) (f := u) hn
  have h₁ := integral_mono hu hv (show u ≤ v from hs)
  rcases (h₀.trans h₁).eq_or_lt with he | hp
  · refine (setIntegral_le_integral hu (Eventually.of_forall hn)).trans ?_
    rw [show (∫ y, u y ∂ν) = 0 from le_antisymm (h₁.trans he.ge) h₀, mul_zero]
  have hn' : ∀ y, 0 ≤ δ * (∫ z, u z ∂ν) * v y :=
    fun y => mul_nonneg (mul_nonneg hd h₀) ((hn y).trans (hs y))
  have hi := hv.const_mul (δ * ∫ z, u z ∂ν)
  have h := (setIntegral_mono_on (hu.const_mul (∫ z, v z ∂ν)).integrableOn
    hi.integrableOn hB loss).trans (setIntegral_le_integral hi (Eventually.of_forall hn'))
  rw [integral_const_mul, integral_const_mul,
    mul_comm (δ * ∫ z, u z ∂ν)] at h
  exact le_of_mul_le_mul_left h hp

/-- A conditional joint table is given by densities f of pairs and the
marginal densities g of cells. The exceptional sets can depend on both
indices. The bound has no cardinality factor. -/
theorem table (V : Finset ι) (Q : Finset κ) {δ : ℝ} (hd : 0 ≤ δ)
    (f : ι → κ → Y → ℝ) (g : κ → Y → ℝ)
    (B : ι → κ → Set Y) (hm : ∀ i ∈ V, ∀ j ∈ Q, MeasurableSet (B i j))
    (hf : ∀ i ∈ V, ∀ j ∈ Q, Integrable (f i j) ν)
    (hg : ∀ j ∈ Q, Integrable (g j) ν)
    (hn : ∀ i ∈ V, ∀ j ∈ Q, ∀ y, 0 ≤ f i j y)
    (hs : ∀ i ∈ V, ∀ j ∈ Q, ∀ y, f i j y ≤ g j y)
    (mass : (∑ i ∈ V, ∑ j ∈ Q, ∫ z, f i j z ∂ν) ≤ 1)
    (loss : ∀ i ∈ V, ∀ j ∈ Q, ∀ y ∈ B i j,
       (∫ z, g j z ∂ν) * f i j y ≤ δ * (∫ z, f i j z ∂ν) * g j y) :
    (∑ i ∈ V, ∑ j ∈ Q, ∫ y in B i j, f i j y ∂ν) ≤ δ := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left mass hd).trans (mul_one δ).le)
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact one_loss hd (hf i hi j hj) (hg j hj) (hn i hi j hj) (hs i hi j hj)
    _ (hm i hi j hj) (loss i hi j hj)

end Posterior

end FlagRecovery.Records
