module
public import CantorModuli.Rounding

/-!
# Cropping a middle interval and restarting the error budget

First control the excess of the longer partner by the quadratic
potential. Then the same two ideal lengths, subject to small grid
errors, define the surviving pieces on both sides.
-/

@[expose] public section
namespace CantorModuli.Pairing
open Finset
open scoped Classical
noncomputable section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

theorem amortize {x y u : 𝕜} (hx : 0 < x) :
    2*u*|x-y| ≤ u^2*x + cost x y := by
  rw [cost,← sub_le_iff_le_add',le_div_iff₀ hx]
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (u*x-(x-y))]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  nlinarith only [sq_nonneg (u*x-(y-x))]

theorem total_excess {I : Type*} (s : Finset I) (x y : I → 𝕜)
    {u : 𝕜} (hu : 0 < u) (hx : ∀ i ∈ s, 0 < x i) (ht : ∑ i ∈ s, x i ≤ 1)
    (hc : ∑ i ∈ s, cost (x i) (y i) ≤ u^2) :
    ∑ i ∈ s, |x i-y i| ≤ u := by
  have hz := sum_le_sum (s := s) fun i hi => amortize (y := y i) (u := u) (hx i hi)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hz
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u)
  linarith only [hz,hc,mul_le_mul_of_nonneg_left ht (sq_nonneg u)]

theorem crop_cost {x y z a e : 𝕜} (hx : 0 < x)
    (hu : |x-z| ≤ e) (hv : |y-z| ≤ e) (he : 2*e ≤ a*x) :
    cost x y ≤ a^2*x := by
  apply scaled hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄,he]

theorem middle {X Y z w x₁ x₂ y₁ y₂ a e : 𝕜}
    (hz : z+w = min X Y)
    (hx : 0 < x₁) (hu : 0 < x₂)
    (h₁ : |x₁-z| ≤ e) (h₂ : |x₂-w| ≤ e)
    (h₃ : |y₁-z| ≤ e) (h₄ : |y₂-w| ≤ e)
    (he : 2*e ≤ a*x₁) (hf : 2*e ≤ a*x₂) :
    X+Y-(x₁+x₂+y₁+y₂) ≤ |X-Y|+4*e ∧
      cost x₁ y₁ + cost x₂ y₂ ≤ a^2*(x₁+x₂) := by
  constructor
  · have hl := (abs_le.mp h₁).1
    have hk := (abs_le.mp h₂).1
    have hh := (abs_le.mp h₃).1
    have hj := (abs_le.mp h₄).1
    rcases le_total X Y with h | h
    · rw [min_eq_left h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hl,hk,hh,hj,hz]
    rw [min_eq_right h] at hz
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hl,hk,hh,hj,hz]
  rw [mul_add]
  exact add_le_add (crop_cost hx h₁ h₃ he) (crop_cost hu h₂ h₄ hf)

/-- The powers used here index blocks of levels. They need not be
uniformly spaced in either of the original boundary metrics. -/
theorem epochs {h : 𝕜} (costs : ℕ → 𝕜) {N : ℕ}
    (hc : ∀ j < N, costs j ≤ h * (1/2:𝕜)^j) (hp : 0 ≤ h) :
    ∑ j ∈ range N, costs j ≤ 2*h := by
  have z : ∀ k : ℕ, ∑ j ∈ range k, h*(1/2:𝕜)^j = 2*h*(1-(1/2:𝕜)^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih,pow_succ]; ring
  apply (sum_le_sum (s := range N) fun j hj => hc j (mem_range.mp hj)).trans
  rw [z]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end
end CantorModuli.Pairing
