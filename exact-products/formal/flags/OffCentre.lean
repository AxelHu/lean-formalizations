import RationalStep
import ConditionalWindow

/-!
An explicit conditional power, retaining the penalty for starting
far from the target. This proof is independent of the strip iteration.
-/

noncomputable section
namespace FlagRecovery.SmallBall
open MeasureTheory Set

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {a V L R : ℝ}

open FlagRecovery.Barrier

namespace Walk
variable (p : Walk μ X a V L)
include p

theorem iterate_weight (ha : 0 < a) (v : a ≤ V) {s : ℝ} (p₀ : 1 ≤ s)
    (time : 64*V ≤ s) (cap : 32*L^2 ≤ s) (n : ℕ) :
    (∫ x, weight s (X n x) ∂μ) ≤
      ((s+3*V)/(s+3*V*n+3*V)) ^ (a/(6*V)) *
        ∫ x, weight (s+3*V*n) (X 0 x) ∂μ := by
  have vp := ha.trans_le v
  have sp : 0 < s := by linarith
  induction n generalizing s with
  | zero =>
    simp [div_self (show s+3*V ≠ 0 by positivity)]
  | succ n ih =>
    have h := ih (s := s+3*V) (by linarith) (by linarith) (by linarith) (by positivity)
    have q : 0 ≤ scale V a s := by unfold scale; positivity
    apply (p.rational ha v p₀ time cap n).trans
    apply (mul_le_mul_of_nonneg_left h q).trans_eq
    rw [Nat.cast_succ, show s+3*V*((n:ℝ)+1) = s+3*V+3*V*n by ring]
    unfold scale
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      div_mul_div_cancel₀ (by positivity)]

theorem window (ha : 0 < a) (v : a ≤ V) {s : ℝ} (p₀ : 1 ≤ s)
    (time : 64*V ≤ s) (cap : 32*L^2 ≤ s) (radius : R^2 ≤ s) (n : ℕ) :
    μ.real {x | |X n x| ≤ R} ≤
      2 * ((s+3*V)/(s+3*V*n+3*V)) ^ (a/(6*V)) *
        ∫ x, weight (s+3*V*n) (X 0 x) ∂μ := by
  have m := (p.seen n).mono (p.sub n) le_rfl
  have b := Occupation.band_measurable R m
  have z := (integrable_const (μ := μ) (1:ℝ)).indicator b
  have t := integral_mono z ((Barrier.integrable p₀ m).const_mul 2) (by
    intro x
    by_cases h : x ∈ {x | |X n x| ≤ R}
    · rw [indicator_of_mem h]
      change 1 ≤ 2 * weight s (X n x)
      change |X n x| ≤ R at h
      have u : (X n x)^2 ≤ R^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      unfold weight
      have sp : 0 < s := by linarith
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    · rw [indicator_of_notMem h]
      exact mul_nonneg (by norm_num) (bounds p₀ _).1)
  rw [integral_indicator_const _ b, smul_eq_mul, mul_one, integral_const_mul] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (p.iterate_weight ha v p₀ time cap n) (by norm_num))

theorem off_centre (ha : 0 < a) (v : a ≤ V) {s : ℝ} (p₀ : 1 ≤ s)
    (time : 64*V ≤ s) (cap : 32*L^2 ≤ s) (radius : R^2 ≤ s)
    (i n : ℕ) {S : Set Ω} (hs : MeasurableSet[p.past i] S)
    {Z : Ω → ℝ} (hz : Measurable[p.past i] Z) :
    μ.real (S ∩ {x | |X (i+n) x-Z x| ≤ R}) ≤
      2 * ((s+3*V)/(s+3*V*n+3*V)) ^ (a/(6*V)) *
        ∫ x in S, weight (s+3*V*n) (X i x-Z x) ∂μ := by
  have t := (p.restart i hs hz).window ha v p₀ time cap radius n
  have m := (p.seen (i+n)).mono (p.sub (i+n)) le_rfl
  have b := Occupation.band_measurable R (m.sub (hz.mono (p.sub i) le_rfl))
  simp only [Pi.sub_apply,add_zero] at t
  rw [measureReal_restrict_apply b,inter_comm] at t
  exact t

end Walk
end FlagRecovery.SmallBall
