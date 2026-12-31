import WindowPrice
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ae_small {A : ℕ → Set Ω} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ m in atTop, μ.real (A m) ≤ Real.exp (-ε * m)) :
    ∀ᵐ x ∂μ, ∀ᶠ m in atTop, x ∉ A m := by
  have hs : Summable (fun n : ℕ => Real.exp (-ε) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  have ht : Summable (fun m => μ.real (A m)) := by
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn
    rwa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, ← Real.exp_nat_mul, mul_comm]
  apply ae_eventually_notMem
  have heq := ENNReal.ofReal_tsum_of_nonneg (fun m => measureReal_nonneg) ht
  have hx (n : ℕ) : ENNReal.ofReal (μ.real (A n)) = μ (A n) := ofReal_measureReal
  simp only [hx] at heq
  rw [← heq]
  exact ENNReal.ofReal_ne_top

theorem real_tail {f : Ω → ℝ} (hm : Measurable f) (hi : Integrable f μ)
    (hp : ∀ x, 0 ≤ f x) (t : ℝ) :
    μ.real {x | t < f x} * t ≤ ∫ x, f x ∂μ := by
  let E := {x | t < f x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have hc : Integrable (E.indicator (fun _ => t)) μ := (integrable_const t).indicator hE
  have H (x : Ω) : E.indicator (fun _ => t) x ≤ f x := by
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx]
      exact le_of_lt hx
    · rw [indicator_of_notMem hx]
      exact hp x
  have h := integral_mono hc hi H
  rwa [integral_indicator hE, setIntegral_const, smul_eq_mul] at h

theorem ae_small_mass {f : ℕ → Ω → ℝ} {p : ℕ → ℝ} {ε : ℝ}
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hp : ∀ n x, 0 ≤ f n x) (he : 0 < ε)
    (h : ∀ᶠ m in atTop, (∫ x, f m x ∂μ) ≤ Real.exp (-p m)) :
    ∀ᵐ x ∂μ, ∀ᶠ m in atTop, f m x ≤ Real.exp (-p m + ε * m) := by
  let A (m : ℕ) := {x | Real.exp (-p m + ε * m) < f m x}
  have hl : ∀ᶠ m in atTop, μ.real (A m) ≤ Real.exp (-ε * m) := by
    filter_upwards [h] with m hn
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-p m + ε * m))).mp
    refine (real_tail (hm m) (hi m) (hp m) _).trans (hn.trans ?_)
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  filter_upwards [ae_small he hl] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

end FlagRecovery.Smooth
