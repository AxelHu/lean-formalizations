import ExponentialTail

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

namespace Depth
variable (W : Depth)

theorem absorb_linear {ε K : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 1 + m * K ≤ Real.exp (ε * m) := by
  have hp : 0 < ε^2 := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * (1+K) / ε^2)), eventually_ge_atTop 1] with m hm hn
  have hm' : 2 * (1+K) ≤ (m : ℝ) * ε^2 := (div_le_iff₀ hp).mp hm
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hn
  have h₂ := Real.pow_div_factorial_le_exp (ε * m) (by positivity) 2
  norm_num at h₂
  linarith [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α := ℝ) m)]

/-- The two terms are the last common cube and all possible earlier
first differences. Constants and polynomial factors may enter the
subexponential prefactor. All prices and exponents use the same units. -/
def bill (d b a : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-W.target d b m) +
    ∑ k ∈ Finset.range (W.cut m), Real.exp (-W.price d b a m (k+1))

theorem bill_bound {a b d ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε) (hb : b ≤ d - ε)
    (hs : ∀ᶠ j in atTop, d - ε - b ≤ a * (W.w (j+1) - W.w j)) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (ε * m) * W.bill (d-ε) b a m ≤
        Real.exp (-(W.target d b m - 3 * ε * m)) := by
  obtain ⟨K,hK,h⟩ := W.total_price ha hb hs
  filter_upwards [absorb_linear (K := K) he] with m hm
  have h₀ : (W.cut m : ℝ) ≤ m := by exact_mod_cast W.short m
  have h₁ := h m (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul,Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h₁
  unfold bill
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h₁)
    (Real.exp_pos (ε * m)).le)
  let c := Real.exp (-W.target (d-ε) b m)
  have h₂ : 1 + (W.cut m : ℝ) * K ≤ Real.exp (ε * m) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₀ hK.le)).trans hm
  have h₃ : c + W.cut m * (K * c) ≤ Real.exp (ε * m) * c := by
    calc
      _ = (1 + W.cut m * K) * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans ?_
  unfold c
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold target
  linarith [mul_le_mul_of_nonneg_left h₀ he.le]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ}

theorem ae_mass_bound {a b d ε : ℝ} (ha : 0 ≤ a) (he : 0 < ε) (hb : b ≤ d - ε)
    (hs : ∀ᶠ j in atTop, d - ε - b ≤ a * (W.w (j+1) - W.w j))
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hp : ∀ n x, 0 ≤ f n x)
    (h : ∀ᶠ m in atTop, (∫ x, f m x ∂μ) ≤ Real.exp (ε * m) * W.bill (d-ε) b a m) :
    ∀ᵐ x ∂μ, ∀ᶠ m in atTop, f m x ≤ Real.exp (-W.target d b m + 4 * ε * m) := by
  have hh : ∀ᶠ m in atTop, (∫ x, f m x ∂μ) ≤ Real.exp (-(W.target d b m - 3 * ε * m)) := by
    filter_upwards [h,W.bill_bound ha he hb hs] with m h₁ h₂ using h₁.trans h₂
  filter_upwards [ae_small_mass (p := fun m => W.target d b m - 3 * ε * m) hm hi hp he hh]
    with x hx
  filter_upwards [hx] with m hm'
  exact hm'.trans_eq (congrArg Real.exp (by ring))
end Depth
end FlagRecovery.Smooth
