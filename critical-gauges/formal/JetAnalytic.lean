import JetNonflat
import Mathlib.Analysis.Analytic.Uniqueness

/-! A nonconstant analytic function on a connected neighbourhood
has a nonconstant finite-order jet at every point of that domain. -/

noncomputable section
open Set Metric Real Filter Topology
open scoped ContDiff
namespace Critical.Cantor.Jets
open Walk Quad Fibre

variable {g : Point → ℝ} {U : Set Point} {x : Point}

theorem analytic_nonflat (h : AnalyticOnNhd ℝ g U) (connected : IsPreconnected U)
    (nc : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) (hx : x ∈ U) : NonflatAt g x := by
  by_contra miss
  unfold NonflatAt at miss
  push Not at miss
  have same : g =ᶠ[𝓝 x] (fun _ => g x) := by
    obtain ⟨p,r,s⟩ := h x hx
    filter_upwards [s.eventually_hasSum_sub] with y sum
    have van : ∀ n : ℕ, n ≠ 0 → p n (fun _ => y-x) = 0 := by
      intro n hn
      have e := s.factorial_smul (y-x) n
      rw [miss n (Nat.pos_of_ne_zero hn),ContinuousMultilinearMap.zero_apply,nsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (by positivity)
    exact (sum.unique (hasSum_single 0 van)).trans (s.coeff_zero _)
  have id := h.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const connected hx same
  obtain ⟨a,ha,b,hb,ne⟩ := nc
  exact ne ((id ha).trans (id hb).symm)

theorem analytic_test (h : AnalyticOnNhd ℝ g U) (connected : IsPreconnected U)
    (nc : ∃ a ∈ U, ∃ b ∈ U, g a ≠ g b) (origin : (0:Point) ∈ U)
    (smooth : ContDiff ℝ ∞ g) :
    ∃ w, fderiv ℝ (g ∘ word w) 0 ex ≠ 0 :=
  successful_test smooth (analytic_nonflat h connected nc origin)

end Critical.Cantor.Jets
end
