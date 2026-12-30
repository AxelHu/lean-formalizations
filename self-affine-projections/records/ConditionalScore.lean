import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Predict
open Finset

variable {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Conditional calibration suffices at a single predictable update. -/
theorem one_step {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {w M : Ω → ℝ} (hw : StronglyMeasurable[m] w)
    (hi : Integrable (w * M) μ) (hm' : Integrable M μ)
    (hfair : μ[M | m] =ᵐ[μ] fun _ => 1) :
    (∫ x, (w * M) x ∂μ) = ∫ x, w x ∂μ := by
  rw [← integral_condExp hm]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hw hi hm', hfair] with x hx hy
  rw [hx, Pi.mul_apply, hy, mul_one]

/-- The stake at a proposed cell starts at its prior mass. -/
def stake (p : ι → Ω → ℝ) (M : ℕ → ι → Ω → ℝ) (n : ℕ) (i : ι) (x : Ω) : ℝ :=
  p i x * ∏ k ∈ range n, M k i x

omit mΩ in
theorem step (p : ι → Ω → ℝ) (M : ℕ → ι → Ω → ℝ) (n : ℕ) (i : ι) :
    stake p M (n + 1) i = stake p M n i * M n i := by
  funext x
  simp only [stake, prod_range_succ, Pi.mul_apply, mul_assoc]

structure Calibrated (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (p : ι → Ω → ℝ) (M : ℕ → ι → Ω → ℝ) (N : ℕ) : Prop where
  sub : ∀ n < N, F n ≤ mΩ
  past : ∀ n < N, ∀ i, StronglyMeasurable[F n] (stake p M n i)
  capital : ∀ n ≤ N, ∀ i, Integrable (stake p M n i) μ
  test : ∀ n < N, ∀ i, Integrable (M n i) μ
  fair : ∀ n < N, ∀ i, μ[M n i | F n] =ᵐ[μ] fun _ => 1

variable {F : ℕ → MeasurableSpace Ω}
  {p : ι → Ω → ℝ} {M : ℕ → ι → Ω → ℝ} {N : ℕ}

theorem stake_mean (h : Calibrated μ F p M N) (i : ι) {n : ℕ} (hn : n ≤ N) :
    (∫ x, stake p M n i x ∂μ) = ∫ x, p i x ∂μ := by
  induction n with
  | zero => simp [stake]
  | succ n ih =>
    have hi := h.capital _ hn i
    rw [step] at hi ⊢
    exact (one_step (h.sub n hn) (h.past n hn i) hi
      (h.test n hn i) (h.fair n hn i)).trans (ih (Nat.le_of_succ_le hn))

end Predict
end FlagRecovery.Records
