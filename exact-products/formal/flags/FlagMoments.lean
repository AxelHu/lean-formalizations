import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A bounded-difference argument for the slope obstruction.
Only orthogonality against the first and third powers of the
preceding sum is used from the martingale assumption.
-/
noncomputable section
namespace FlagRecovery.Slope
open Set MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def partialSum (d : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0     => fun _ => 0
  | n + 1 => fun x => partialSum d n x + d n x

variable {d : ℕ → Ω → ℝ} {B v : ℝ}

structure Differences (μ : Measure Ω) (d : ℕ → Ω → ℝ) (B v : ℝ) : Prop where
  meas : ∀ n, Measurable (d n)
  bound : ∀ n x, |d n x| ≤ B
  second : ∀ n, ∫ x, d n x ^ 2 ∂μ = v
  linear : ∀ n, ∫ x, partialSum d n x * d n x ∂μ = 0
  cubic : ∀ n, ∫ x, partialSum d n x ^ 3 * d n x ∂μ = 0

namespace Differences
variable (h : Differences μ d B v)
include h

omit [IsProbabilityMeasure μ] in
theorem measSum (n) : Measurable (partialSum d n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.add (h.meas n)

omit [IsProbabilityMeasure μ] in
theorem boundSum (n) (x) : |partialSum d n x| ≤ (n : ℝ)*B := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (h.bound n x))

theorem intPow (n k : ℕ) : Integrable (fun x => partialSum d n x ^ k) μ := by
  refine (integrable_const (((n : ℝ)*B)^k)).mono'
    ((h.measSum n).pow_const k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.boundSum n x) k

theorem intCross (n k : ℕ) :
    Integrable (fun x => partialSum d n x ^ k * d n x) μ := by
  exact (h.intPow n k).mul_bdd (h.meas n).aestronglyMeasurable
    (c := B) (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact h.bound n x))

theorem intSecond (n : ℕ) : Integrable (fun x => d n x ^ 2) μ := by
  refine (integrable_const (B^2)).mono' ((h.meas n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.bound n x) 2

omit [IsProbabilityMeasure μ] in
theorem nonneg : 0 ≤ v := by
  rw [← h.second 0]
  exact integral_nonneg (fun x => sq_nonneg _)

theorem secondSum (n : ℕ) :
    (∫ x, partialSum d n x ^ 2 ∂μ) = (n : ℝ)*v := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have int : Integrable (fun x => partialSum d n x * d n x) μ := by
      simpa only [pow_one] using h.intCross n 1
    calc
      _ = ∫ x, (partialSum d n x ^ 2 + 2*(partialSum d n x * d n x))
                + d n x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [partialSum]
        ring
      _ = _ := by
        erw [integral_add ((h.intPow n 2).add (int.const_mul 2)) (h.intSecond n),
            integral_add (h.intPow n 2) (int.const_mul 2), integral_const_mul,
            ih, h.linear, h.second, Nat.cast_succ]
        ring

omit h [IsProbabilityMeasure μ] in
theorem fourthPointwise {a b B : ℝ} (hb : |b| ≤ B) :
    (a+b)^4 ≤ (a^4 + 4*(a^3*b)) + 8*B^2*a^2 + 3*B^4 := by
  have h2 : b^2 ≤ B^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h4 : b^4 ≤ B^4 := by
    simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ b^4 by positivity)] using
      pow_le_pow_left₀ (abs_nonneg _) hb 4
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg a), h4,
    sq_nonneg (a*b-b^2)]

theorem fourthSum (n : ℕ) :
    (∫ x, partialSum d n x ^ 4 ∂μ) ≤ (8*B^2*v+3*B^4)*(n : ℝ)^2 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have i := h.intPow n 4
    have j := (h.intCross n 3).const_mul (4:ℝ)
    have k := (h.intPow n 2).const_mul (8*B^2)
    have l : Integrable (fun _ : Ω => 3*B^4) μ := integrable_const _
    calc
      _ ≤ ∫ x, (partialSum d n x ^ 4 + 4*(partialSum d n x ^ 3 * d n x)) +
          8*B^2*partialSum d n x ^ 2 + 3*B^4 ∂μ :=
        integral_mono (h.intPow (n+1) 4) (((i.add j).add k).add l)
          (fun x => fourthPointwise (a := partialSum d n x) (h.bound n x))
      _ ≤ _ := by
        erw [integral_add ((i.add j).add k) l, integral_add (i.add j) k,
          integral_add i j, integral_const_mul, integral_const_mul, h.cubic,
          h.secondSum, integral_const, probReal_univ, one_smul, Nat.cast_succ]
        have hv := h.nonneg
        nlinarith only [ih, show 0 ≤ B^2*v*((n:ℝ)+1) by positivity,
          show 0 ≤ B^4*(n:ℝ) by positivity]

end Differences
end FlagRecovery.Slope
