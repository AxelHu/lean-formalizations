import MomentTail

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Predict
open Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F : ℕ → MeasurableSpace Ω}
  {p : ι → Ω → ℝ} {M : ℕ → ι → Ω → ℝ} {N : ℕ}

theorem cell_tail (h : Calibrated μ F p M N) (U : Finset ι)
    (hp : ∀ i ∈ U, ∀ x, 0 ≤ p i x)
    (hM : ∀ n < N, ∀ i ∈ U, ∀ x, 0 < M n i x)
    (hnorm : ∑ i ∈ U, (∫ x, p i x ∂μ) ≤ 1)
    (L : Ω → ι) (hL : ∀ x, L x ∈ U)
    {E : Set Ω} {D T a C : ℝ}
    (hscore : ∀ x ∉ E, (D + a) * T ≤ ∑ k ∈ range N, Real.log (M k (L x) x))
    (hE : μ.real E ≤ C * Real.exp (-a * T)) :
    μ.real {x | Real.exp (-D * T) < p (L x) x} ≤ (C + 1) * Real.exp (-a * T) := by
  let B : Set Ω := {x | 0 < p (L x) x ∧ -Real.log (p (L x) x) <
      (∑ k ∈ range N, Real.log (M k (L x) x)) - a * T}
  have hsub : {x | Real.exp (-D * T) < p (L x) x} ⊆ E ∪ B := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl he
    have ht : Real.exp (-D * T) < p (L x) x := hx
    have hpos := (Real.exp_pos _).trans ht
    exact Or.inr ⟨hpos, by linarith [hscore x he, (Real.lt_log_iff_exp_lt hpos).mpr ht]⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [add_mul, one_mul, neg_mul a]
  rw [neg_mul a] at hE
  exact add_le_add hE (prediction h U hp hM hnorm L hL _)

/-- Reduction to a linear-deviation estimate for the log score. The
serving probability can be random, as when a past state is observed. -/
theorem cell_moment (h : Calibrated μ F p M N) (U : Finset ι)
    (hp : ∀ i ∈ U, ∀ x, 0 ≤ p i x)
    (hp' : ∀ i ∈ U, ∀ x, p i x ≤ 1)
    (hM : ∀ n < N, ∀ i ∈ U, ∀ x, 0 < M n i x)
    (hnorm : ∑ i ∈ U, (∫ x, p i x ∂μ) ≤ 1)
    (L : Ω → ι) (hL : ∀ x, L x ∈ U) (hm : Measurable fun x => p (L x) x)
    {E : Set Ω} {D T a t C : ℝ}
    (hT : 0 < T) (ht : 0 < t) (hC : 0 ≤ C) (hsmall : D * t ≤ a)
    (hscore : ∀ x ∉ E, (D + a) * T ≤ ∑ k ∈ range N, Real.log (M k (L x) x))
    (hE : μ.real E ≤ C * Real.exp (-a * T))
    (hi : 0 < ∫ x, p (L x) x ^ t ∂μ) :
    D - Real.log (1 + (C + 1)) / (T * t) ≤
      -Real.log (∫ x, p (L x) x ^ t ∂μ) / (T * t) := by
  have hbad := cell_tail h U hp hM hnorm L hL hscore hE
  exact finite_scale_log (g := fun x => p (L x) x)
    (fun x => hp _ (hL x) x) (fun x => hp' _ (hL x) x)
    (measurableSet_lt measurable_const hm) hT ht (by positivity) hsmall
    (fun _ hx => le_of_not_gt hx) hbad hi

end Predict
end FlagRecovery.Records
