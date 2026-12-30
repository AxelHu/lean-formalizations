import BandIntegral

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Band
open Finset
variable {ι Ξ Z : Type*} [MeasurableSpace Ξ] [MeasurableSpace Z]

/-- Contribution from all whole pairs of neighbouring pieces. The diagonal
condition is on m. The conditional bound only estimates the phase average
for each frequency, without regularity of either amplitude. -/
theorem moving_band (μ : Measure Ξ) (ν : Measure Z)
    (s : Finset ι) (nb : ι → Finset ι)
    {near : ι → ι → Prop} [DecidableRel near] {m M : ι → ℝ}
    (f : ι → Ξ → ℂ) (phase : ι → ι → Ξ → Z → ℂ)
    {A D F L : ℝ}
    (hn : ∀ i ∈ s, nb i ⊆ s) (hm : ∀ i ∈ s, 0 < m i)
    (hM : ∀ i ∈ s, m i ≤ M i) (budget : (∑ i ∈ s, M i) ≤ 1)
    (major : ∀ i ∈ s, (∑ j ∈ nb i, M j) ≤ A)
    (vertical : ∀ i ∈ s, (∑ j ∈ nb i with near i j, m j) ≤ A * D ^ 2)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hF : 0 ≤ F) (hL : 0 < L)
    (h₂ : ∀ i ∈ s, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    (localEnergy : ∀ i ∈ s, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ L * m i * M i)
    (oscillation : ∀ i ∈ s, ∀ j ∈ nb i, ∀ᵐ x ∂μ,
       ‖∫ z, phase i j x z ∂ν‖ ≤ if near i j then 1 else F) :
    (∑ i ∈ s, ∑ j ∈ nb i, ∫ x, term ν (f i) (f j) (phase i j) x ∂μ) ≤
      L * A * (D + F) := by
  let b (i j : ι) := (∫ x, term ν (f i) (f j) (phase i j) x ∂μ) / (L * weight m M i)
  have hw : ∀ i ∈ s, 0 < weight m M i := by
    intro i hi
    exact mul_pos (Real.sqrt_pos.mpr (hm i hi)) (Real.sqrt_pos.mpr ((hm i hi).trans_le (hM i hi)))
  have sq : ∀ i ∈ s, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ L * weight m M i ^ 2 := by
    intro i hi
    rw [weight, mul_pow, Real.sq_sqrt (hm i hi).le,
        Real.sq_sqrt ((hm i hi).le.trans (hM i hi)), ← mul_assoc]
    exact localEnergy i hi
  have rowbound : ∀ i ∈ s, ∀ j ∈ nb i,
      b i j ≤ (if near i j then 1 else F) * weight m M j := by
    intro i hi j hj
    have hj' := hn i hi hj
    have factor : (0 : ℝ) ≤ if near i j then 1 else F := by split <;> positivity
    unfold b
    rw [div_le_iff₀ (mul_pos hL (hw i hi)), mul_comm _ (L * weight m M i)]
    exact integral_pair _ _ _ (hw i hi) (hw j hj') factor hL.le
      (h₂ i hi) (h₂ j hj') (sq i hi) (sq j hj') (oscillation i hi j hj)
  have h := pair_sum s nb (near := near) b hn (fun i hi => (hm i hi).le)
    hM budget major vertical hA hD hF hL.le
    (fun i hi j hj e => by simpa only [if_pos e, one_mul] using rowbound i hi j hj)
    (fun i hi j hj e => by simpa only [if_neg e] using rowbound i hi j hj)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j _
  exact (mul_div_cancel₀ _ (mul_pos hL (hw i hi)).ne').symm

end Band

end FlagRecovery.Records
