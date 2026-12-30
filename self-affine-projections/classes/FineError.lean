import TestConstants

noncomputable section
namespace FlagRecovery.Density
open Finset

namespace Cells
open Real

variable {Ω : Type*} {p : Ω → ℝ} {Q : Finset Ω} {u : ℕ → Ω → ℝ}
    {a δ C β : ℝ} {M J : ℕ}

theorem fine_bound (h : Choice δ C β a M) (hc : 0 < C) (hb : 0 < β)
    (ht : 0 ≤ ∑ x ∈ Q, p x) (hm : M ≤ J)
    (hu : ∀ m ∈ Ico M J, (∑ x ∈ Q, p x * |u (m+1) x - u m x|) ≤
      C * exp (-(m*β)) * ∑ x ∈ Q, p x) :
    variation p Q a M J u ≤ δ/8 * ∑ x ∈ Q, p x := by
  let r := exp (-(β/2))
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr' : 0 < r := exp_pos _
  have hn := mul_le_mul_of_nonneg_left (geom hr' hm)
    (show 0 ≤ C * exp (β/2) by positivity)
  have h₁ : C * exp (β/2) * (∑ m ∈ Ico M J, r^m) ≤ δ/8 := by
    have hc' := hn.trans h.tail
    apply (mul_le_mul_iff_right₀ (show 0 < 1-r by linarith)).mp
    change C * exp (β/2) * ((1-r) * ∑ m ∈ Ico M J, r^m) ≤ δ/8 * (1-r) at hc'
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ ht)
  unfold variation
  rw [mul_sum (s:=Ico M J), sum_mul (s:=Ico M J)]
  apply sum_le_sum
  intro m hx
  have he := mul_le_mul_of_nonneg_left (hu m hx)
    (exp_pos (((m+1:ℕ):ℝ)*a)).le
  apply le_trans he
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (envelope h.slow m) hc.le) ht
  dsimp [r]
  linarith

/-- Exponential L¹ approximation of the test suffices. -/
theorem difference_bound {v : Ω → ℝ} (hp : ∀ x ∈ Q, 0 ≤ p x)
    (hc : 0 < C) (hb : 0 < β)
    (hu : ∀ m ∈ Icc M J, (∑ x ∈ Q, p x * |u m x - v x|) ≤
      (C/2) * exp (-(m*β)) * ∑ x ∈ Q, p x) (m : ℕ) (hm : m ∈ Ico M J) :
    (∑ x ∈ Q, p x * |u (m+1) x - u m x|) ≤
      C * exp (-(m*β)) * ∑ x ∈ Q, p x := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
  have hv := hu m (mem_Icc.mpr ⟨h₁,h₂.le⟩)
  have hw := hu (m+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hs (x : Ω) (hx : x ∈ Q) : p x * |u (m+1) x - u m x| ≤
      p x * |u (m+1) x - v x| + p x * |u m x - v x| := by
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp x hx)
    rw [abs_sub_comm (u m x)]
    exact abs_sub_le _ _ _
  have hf := sum_le_sum hs
  rw [sum_add_distrib] at hf
  have he : exp (-(((m+1:ℕ):ℝ)*β)) ≤ exp (-(m*β)) := by
    rw [exp_le_exp, Nat.cast_succ]
    linarith
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (show 0 ≤ C/2 by positivity)) (sum_nonneg hp)
  linarith

end Cells
end FlagRecovery.Density
