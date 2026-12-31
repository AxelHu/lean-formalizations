import InverseDepth
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

namespace Depth
variable (W : Depth)

theorem prefix_credit {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : ∀ᶠ j in atTop, q ≤ a * (W.w (j + 1) - W.w j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ, i ≤ j →
        q * (j - (i : ℝ)) ≤ a * (W.w j - W.w i) + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have grow (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) :
      q * (j - (i : ℝ)) ≤ a * (W.w j - W.w i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Nat.cast_succ]
      linarith [hN j (hi.trans hj)]
  refine ⟨q * N, by positivity, ?_⟩
  intro i j hij
  have h₀ : 0 ≤ q * (N : ℝ) := by positivity
  by_cases hi : N ≤ i
  · exact (grow i j hi hij).trans (le_add_of_nonneg_right h₀)
  have h₁ := mul_le_mul_of_nonneg_left (W.mono (le_of_not_ge hi)) ha
  have h₂ : 0 ≤ q * (i : ℝ) := by positivity
  by_cases hj : N ≤ j
  · linarith [grow N j le_rfl hj]
  · have h₃ : (j : ℝ) ≤ N := by exact_mod_cast le_of_not_ge hj
    linarith [mul_le_mul_of_nonneg_left h₃ hq, mul_le_mul_of_nonneg_left (W.mono hij) ha]

/-- The base mass, the random projection and the independent digit
have separate prices. A first disagreement at any earlier depth costs
at least the target price, up to one fixed additive constant. -/
def price (d b a : ℝ) (m k : ℕ) : ℝ :=
  d * k + b * ((m : ℝ) - k) + a * max ((m : ℝ) - W.w k) 0

def target (d b : ℝ) (m : ℕ) : ℝ := b * m + (d - b) * W.cut m

theorem price_bound {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ d)
    (hs : ∀ᶠ j in atTop, d - b ≤ a * (W.w (j+1) - W.w j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m k : ℕ, k ≤ W.cut m →
      W.target d b m - C ≤ W.price d b a m k := by
  have hd := sub_nonneg.mpr hb
  obtain ⟨C,hC,h⟩ := W.prefix_credit ha hd hs
  refine ⟨C + (d - b), by positivity, ?_⟩
  intro m k hk
  unfold price target
  have hz := mul_nonneg ha (le_max_right ((m : ℝ) - W.w k) 0)
  rcases hk.eq_or_lt with h₀ | h₀
  · subst k
    linarith
  have hm := W.miss (show W.cut m - 1 < W.cut m by omega)
  have he := h k (W.cut m - 1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at he
  have hu := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right hm.le (W.w k)).trans (le_max_left _ 0)) ha
  linarith

theorem total_price {a b d : ℝ} (ha : 0 ≤ a) (hb : b ≤ d)
    (hs : ∀ᶠ j in atTop, d - b ≤ a * (W.w (j+1) - W.w j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, ∀ v : ℕ → ℝ, (∀ k, 0 ≤ v k) →
      (∑ k ∈ Finset.range (W.cut m), v k * Real.exp (-W.price d b a m (k+1))) ≤
        (∑ k ∈ Finset.range (W.cut m), v k) * (K * Real.exp (-W.target d b m)) := by
  obtain ⟨C,_,h⟩ := W.price_bound ha hb hs
  refine ⟨Real.exp C,Real.exp_pos _,?_⟩
  intro m v hv
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  refine mul_le_mul_of_nonneg_left ?_ (hv _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [h m (k+1) (Finset.mem_range.mp hk)])
end Depth
end FlagRecovery.Smooth
