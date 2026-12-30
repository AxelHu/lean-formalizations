import CommonInput.Conservation
import CommonInput.Gap

/-! From uniformly small quadratics to a common-kernel projector estimate. -/

noncomputable section

namespace CommonInput

namespace Rigid

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The row test, the residual bound for the common kernel, and one
accurate linear combination imply the projector estimate.  No bound
on an individual combination coefficient is needed. -/
theorem stack {ι : Type*} [Fintype ι] (J K : Submodule ℝ E)
    (S : ι → E →ₗ[ℝ] E) (a : ι → E) (b y : E) (c : ι → ℝ)
    {t L v : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hv : 0 ≤ v)
    (kill : ∀ x ∈ K, ∀ i, S i x = 0)
    (stable : ∀ x : E, ∀ u : ℝ, 0 ≤ u → (∀ i, ‖S i x‖ ≤ u) → ‖Kᗮ.starProjection x‖ ≤ L * u)
    (approx : ∀ x : E, ‖x‖ ≤ 1 → ‖Jᗮ.starProjection x - ∑ i, c i • S i x‖ ≤ v)
    (small : ∀ i, ∀ x ∈ J, ‖x‖ ≤ 1 → |test (S i) (a i) b y x| ≤ t ^ 2 / 2) :
    dist J.starProjection K.starProjection ≤ L * t + v := by
  apply gap _ _ (mul_nonneg hL ht) hv
  · intro x hx hn
    apply stable x t ht
    intro i
    exact small_row _ _ _ _ _ ht (small i x hx hn)
      (small i (-x) (J.neg_mem hx) (by simpa using hn))
      (small i 0 (J.zero_mem) (by simp))
  · intro x hx hn
    have eq : (∑ i, c i • S i x) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [kill x hx i, smul_zero])
    simpa only [eq, sub_zero] using approx x hn

end Rigid

end CommonInput
