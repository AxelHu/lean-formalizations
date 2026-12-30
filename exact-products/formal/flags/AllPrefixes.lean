import PrefixRatio
import Mathlib.Analysis.PSeries

/-!
A simultaneous bound at all candidate start and end indices.
Taking a polynomial number of intervals costs only a logarithmic
loss in log probability. Intervals can be selected on the full path.
-/

noncomputable section
namespace FlagRecovery.Charge
open MeasureTheory Finset Filter ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : ℕ → Type*} [∀ n, Fintype (T n)]

def allowance (n k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((n+1 : ℕ) : ℝ)^2 * ((k:ℝ)+1))

def tailCost (n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ)^2

theorem finite : (∑' n, ENNReal.ofReal (tailCost n)) ≠ ⊤ := by
  have h : Summable tailCost :=
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)).comp_injective
      (i := fun n : ℕ => n+1) Nat.succ_injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold tailCost; positivity) h]
  exact ENNReal.ofReal_ne_top

theorem one (n k : ℕ) (G : Ω → ℝ≥0∞) (meas : Measurable G)
    (bound : (∫⁻ x, G x ∂μ) ≤ k) :
    μ {x | allowance n k ≤ G x} ≤ ENNReal.ofReal (tailCost n) := by
  have p : allowance n k ≠ 0 := by
    unfold allowance
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine (meas_ge_le_lintegral_div meas.aemeasurable p ENNReal.ofReal_ne_top).trans ?_
  apply ENNReal.div_le_of_le_mul
  refine bound.trans ?_
  unfold allowance tailCost
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast k]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  field_simp
  linarith

theorem many {L : ∀ n, T n → Ω → ℝ≥0∞}
    (meas : ∀ n i, Measurable (L n i))
    (bound : ∀ n i, (∫⁻ x, L n i x ∂μ) ≤ 1) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i : T n,
      L n i x < allowance n (Fintype.card (T n)) := by
  let G (n : ℕ) (x : Ω) := ∑' i, L n i x
  let E (n : ℕ) := {x | allowance n (Fintype.card (T n)) ≤ G n x}
  have size (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (tailCost n) := by
    apply one n _ (G n) (Measurable.ennreal_tsum (meas n))
    unfold G
    rw [lintegral_tsum (fun i => (meas n i).aemeasurable)]
    refine (ENNReal.tsum_le_tsum (bound n)).trans_eq ?_
    simp
  have small := (ENNReal.tsum_le_tsum size).trans_lt finite.lt_top
  filter_upwards [ae_eventually_notMem small.ne] with x hx
  filter_upwards [hx] with n hn
  intro i
  have le : L n i x ≤ G n x := ENNReal.le_tsum (f := fun j => L n j x) i
  exact le.trans_lt (lt_of_not_ge hn)

theorem all_intervals {B I J : Type*} [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    (r : ∀ n, T n → Trial μ B I J) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ i : T n,
      (r n i).value x < allowance n (Fintype.card (T n)) :=
  many (fun n i => (r n i).measured) (fun n i => (r n i).fair)

end FlagRecovery.Charge
