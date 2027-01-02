import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open Set
namespace FlatJets
namespace Propagation

variable {u : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {L : ℝ}

/-- w j is h times the (j+1)-st weight quotient. -/
structure Chain (u : ℕ → ℝ → ℝ) (w : ℕ → ℝ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  mono : Monotone w
  small : ∀ i, ∀ t ∈ Icc 0 L, |u i t| ≤ (1/2 : ℝ)^i
  deriv : ∀ i, ∀ t ∈ Icc 0 L, HasDerivAt (u i) (2 * w i * u (i+1) t) t

def Bound (u : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) : Prop :=
  ∀ i, |u i x| ≤ (1/2 : ℝ)^n

def step (w : ℕ → ℝ) (n : ℕ) : ℝ := 1 / (4 * w n)

/-- One transition by backward induction over derivative order. -/
theorem Chain.move (h : Chain u w L) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ L) (hs : y - x ≤ step w n)
    (hb : Bound u (n+1) x) : Bound u n y := by
  let b := (1/2 : ℝ)^n
  have hp : 0 < b := by unfold b; positivity
  have hw := h.pos n
  have hm : ∀ i ≥ n, ∀ t ∈ Icc x y, |u i t| ≤ b := by
    intro i hi t ht
    exact (h.small i t ⟨hx.trans ht.1, ht.2.trans hy⟩).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
  have hd (i : ℕ) (hi : i < n) (hh : ∀ t ∈ Icc x y, |u (i+1) t| ≤ b) :
      ∀ t ∈ Icc x y, |u i t| ≤ b := by
    intro t ht
    have hp' := h.pos i
    have hlim (z) (hz : z ∈ Icc x y) : ‖2 * w i * u (i+1) z‖ ≤ 2 * w n * b := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * w i)]
      exact mul_le_mul (by gcongr; exact h.mono hi.le) (hh z hz) (abs_nonneg _)
        (by positivity)
    have hg := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u i) (f' := fun z => 2 * w i * u (i+1) z)
      (fun z hz => (h.deriv i z ⟨hx.trans hz.1, hz.2.trans hy⟩).hasDerivWithinAt)
      hlim (left_mem_Icc.mpr hxy) ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hg
    have hz : |u i t - u i x| ≤ b/2 := calc
      _ ≤ 2 * w n * b * (t - x) := hg
      _ ≤ 2 * w n * b * step w n :=
        mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 x).trans hs) (by positivity)
      _ = b/2 := by unfold step; field_simp; norm_num
    have hinit : |u i x| ≤ b/2 := by
      simpa only [b, pow_succ, div_eq_mul_inv, one_mul] using hb i
    linarith [(abs_sub_abs_le_abs_sub (u i t) (u i x)).trans hz]
  intro i
  rcases le_total n i with hi | hi
  · exact hm i hi y (right_mem_Icc.mpr hxy)
  · exact Nat.decreasingInduction' (P := fun j => ∀ t ∈ Icc x y, |u j t| ≤ b)
      (fun j hj _ => hd j hj) hi (hm n le_rfl) y (right_mem_Icc.mpr hxy)

end Propagation
end FlatJets
