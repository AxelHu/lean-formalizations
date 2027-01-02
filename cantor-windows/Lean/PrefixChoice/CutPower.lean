module
public import PrefixChoice.CutWork
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Tactic.FieldSimp

/-!
# A power estimate at the exact contraction exponent
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {U : Type} {p a δ D : ℝ}

/-- Convexity of the inverse power, with the coefficient left in
multiplicative form. -/
theorem power_sum (S : Finset U) (hS : #S = r) (hr : 0 < r) (f : U → ℝ)
    (hf : ∀ u ∈ S, 0 ≤ f u) (hp : 1 ≤ p)
    (hc : δ * (r:ℝ)^p = (r:ℝ)) :
    δ * (∑ u ∈ S, f u)^p ≤ ∑ u ∈ S, (f u)^p := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hu : ∑ _u ∈ S, (r:ℝ)⁻¹ = 1 := by
    rw [sum_const,hS,nsmul_eq_mul,mul_inv_cancel₀ hr'.ne']
  have hv := (convexOn_rpow hp).map_sum_le
    (w := fun _ => (r:ℝ)⁻¹) (p := f) (fun _ _ => by positivity) hu hf
  simp only [smul_eq_mul,← mul_sum] at hv
  rw [Real.mul_rpow (by positivity) (sum_nonneg hf),Real.inv_rpow hr'.le] at hv
  have hk : (r:ℝ)^p ≠ 0 := by positivity
  have he : (r:ℝ)⁻¹ * δ = ((r:ℝ)^p)⁻¹ := by
    apply (mul_right_cancel₀ hk)
    rw [inv_mul_cancel₀ hk,mul_assoc,hc,inv_mul_cancel₀ hr'.ne']
  rw [← he,mul_assoc] at hv
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hr')).mp hv

/-- The additive term 2−leaves absorbs all singleton children at once.
Consequently even a cut that attains Jensen equality costs no slack. -/
theorem pay_cut (S : Finset U) (hS : #S = r) (hr : 0 < r)
    (s w : U → ℝ) (hs : ∀ u ∈ S, 0 ≤ s u)
    (hp : 1 ≤ p) (hl : 0 < δ) (hc : δ * (r:ℝ)^p = (r:ℝ))
    (hd : 0 ≤ D) (hill : ∀ u ∈ S, (s u)^p + s u ≤ D * w u + 2)
    (hw : ∑ u ∈ S, w u ≤ δ * a)
    (hn : 2*(r:ℝ) ≤ (1-δ) * (∑ u ∈ S, s u)) :
    (∑ u ∈ S, s u)^p + (∑ u ∈ S, s u) ≤ D * a + 2 := by
  have hi := sum_le_sum hill
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,hS,nsmul_eq_mul] at hi
  have hj := mul_le_mul_of_nonneg_left hw hd
  have hu := power_sum S hS hr s hs hp hc
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [hi,hj,hu,hn,hl]

theorem leaf_work (T : Finset (ℕ → α)) (n : ℕ) :
    #(nodes T n) ≤ work T n 1 + 1 := by
  cases n with
  | zero => exact card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
  | succ n =>
    rw [work,sum_range_succ]
    omega

end PrefixChoice.Window
