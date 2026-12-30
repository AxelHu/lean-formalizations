import PosteriorUpper

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Posterior
open Finset

/-- Lower tail on a cell follows by integrating the joint density,
using the volume of its projected support. All numbers are nonnegative
real numbers. The sets need only obey their size bounds, with no control
on multiplicities. -/
theorem lower {Y κ : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (Q : Finset κ) (B : κ → Set Y)
    (f : κ → Y → ℝ) (p : κ → ℝ) {δ h C : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hp : ∀ j ∈ Q, 0 ≤ p j) (budget : (∑ j ∈ Q, p j) ≤ 1)
    (hB : ∀ j ∈ Q, MeasurableSet (B j)) (fin : ∀ j ∈ Q, ν (B j) < ⊤)
    (vol : ∀ j ∈ Q, ν.real (B j) ≤ C * h)
    (hf : ∀ j ∈ Q, Integrable (f j) ν)
    (small : ∀ j ∈ Q, ∀ y ∈ B j, h * f j y ≤ δ * p j) :
    (∑ j ∈ Q, ∫ y in B j, f j y ∂ν) ≤ C * δ := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left budget
    (mul_nonneg hC hδ)).trans (mul_one _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hi : IntegrableOn (fun _ => δ * p j) (B j) ν := integrableOn_const (fin j hj).ne
  have h := setIntegral_mono_on ((hf j hj).const_mul h).integrableOn hi
    (hB j hj) (small j hj)
  rw [integral_const_mul, setIntegral_const, smul_eq_mul] at h
  refine le_of_mul_le_mul_left (h.trans ?_) hh
  refine (mul_le_mul_of_nonneg_right (vol j hj) (mul_nonneg hδ (hp j hj))).trans ?_
  exact le_of_eq (by ring)

end Posterior

end FlagRecovery.Records
