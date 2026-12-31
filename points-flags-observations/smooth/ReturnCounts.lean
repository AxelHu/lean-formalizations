import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace FlagRecovery.Smooth

open MeasureTheory Filter Set
open scoped Topology

/-! Counts may be zero off an arbitrary deterministic grid.  The same
normalization must be used at the two ends of the observation window. -/

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} {z : ℕ → ℝ}

def hits (A : ℕ → Set Ω) (z : ℕ → ℝ) (N : ℕ) (x : Ω) : ℝ :=
  z N * ∑ n ∈ Finset.range N, (A n).indicator (fun _ => (1 : ℝ)) x

def densitySum (μ : Measure Ω) (A : ℕ → Set Ω) (z : ℕ → ℝ)
    (B : Set Ω) (N : ℕ) : ℝ :=
  z N * ∑ n ∈ Finset.range N, μ.real (B ∩ A n)

def CountLimit (μ : Measure Ω) (z : ℕ → ℝ) (A : ℕ → Set Ω) : Prop :=
  ∀ B : Set Ω, MeasurableSet B → Tendsto (densitySum μ A z B) atTop (𝓝 (μ.real B))

theorem countLimit_of_L1 (hA : ∀ n, MeasurableSet (A n))
    (h : Tendsto (fun N => ∫ x, ‖hits A z N x - 1‖ ∂μ) atTop (𝓝 0)) :
    CountLimit μ z A := by
  intro B _
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h
  let f (n : ℕ) := (A n).indicator (fun _ => (1 : ℝ))
  have hf (n : ℕ) : Integrable (f n) μ := (integrable_const _).indicator (hA n)
  have hi : Integrable (hits A z N) μ :=
    (integrable_finset_sum (Finset.range N) (f := f) (fun n _ => hf n)).const_mul _
  have he : ∫ x in B, (hits A z N x - 1) ∂μ = densitySum μ A z B N - μ.real B := by
    rw [integral_sub hi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
      mul_one]
    unfold hits densitySum
    rw [integral_const_mul, integral_finset_sum (f := f) _ (fun n _ => (hf n).integrableOn)]
    congr 2
    apply Finset.sum_congr rfl
    intro n _
    unfold f
    rw [setIntegral_indicator (hA n), setIntegral_const, smul_eq_mul, mul_one]
  rw [← he]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (hi.sub (integrable_const (1 : ℝ))).norm
      (Eventually.of_forall fun _ => norm_nonneg _))

def recurs (A : ℕ → Set Ω) : Set Ω := {x | ∃ᶠ n in atTop, x ∈ A n}

def tailsOf (A : ℕ → Set Ω) (N : ℕ) : Set Ω := ⋃ n ≥ N, A n

omit [MeasurableSpace Ω] in
theorem recurs_eq (A : ℕ → Set Ω) : recurs A = ⋂ N, tailsOf A N := by
  ext x
  simp [recurs, tailsOf, frequently_atTop]

theorem tails_measurable (hA : ∀ n, MeasurableSet (A n)) (N : ℕ) :
    MeasurableSet (tailsOf A N) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hA n

theorem recurs_measurable (hA : ∀ n, MeasurableSet (A n)) :
    MeasurableSet (recurs A) := by
  rw [recurs_eq]
  exact MeasurableSet.iInter (tails_measurable hA)

end FlagRecovery.Smooth
