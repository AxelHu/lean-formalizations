import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FlagRecovery.Records

open MeasureTheory Filter Set
open scoped Topology

namespace Response
open Finset
open scoped ComplexConjugate

variable {ι Ω : Type*}

def mix (s : Finset ι) (z : ι → ℂ) (f : ι → Ω → ℝ) (x : Ω) : ℂ :=
  ∑ i ∈ s, z i * f i x

def product (z : ι → ℂ) (f : ι → Ω → ℝ) (i j : ι) (x : Ω) : ℝ :=
  (z i * conj (z j)).re * (f i x * f j x)

theorem expand (s : Finset ι) (z : ι → ℂ) (f : ι → Ω → ℝ) (x : Ω) :
    ‖mix s z f x‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, product z f i j x := by
  have h : ‖mix s z f x‖ ^ 2 = (mix s z f x * conj (mix s z f x)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [h]
  unfold mix
  rw [map_sum, Finset.sum_mul, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  unfold product
  rw [map_mul, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem energy (s : Finset ι) (z : ι → ℂ) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ) :
    (∫ x, ‖mix s z f x‖ ^ 2 ∂μ) =
      ∑ i ∈ s, ∑ j ∈ s, (z i * conj (z j)).re * (∫ x, f i x * f j x ∂μ) := by
  have hprod : ∀ i ∈ s, ∀ j ∈ s, Integrable (product z f i j) μ :=
    fun i hi j hj => (h i hi j hj).const_mul _
  simp_rw [expand]
  rw [integral_finset_sum s (fun i hi => integrable_finset_sum s (hprod i hi))]
  apply sum_congr rfl
  intro i hi
  rw [integral_finset_sum s (hprod i hi)]
  apply sum_congr rfl
  intro j _
  exact integral_const_mul _ _

theorem energy_integrable (s : Finset ι) (z : ι → ℂ) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ) :
    Integrable (fun x => ‖mix s z f x‖ ^ 2) μ := by
  simp_rw [expand]
  exact integrable_finset_sum s (fun i hi =>
    integrable_finset_sum s (fun j hj => (h i hi j hj).const_mul _))

theorem energy_upper (s : Finset ι) {z : ι → ℂ} {f : ι → Ω → ℝ}
    {p : ι → ℝ} {K : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun x => f i x * f j x) μ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ p i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, |∫ x, f i x * f j x ∂μ| ≤ K i j) :
    (∫ x, ‖mix s z f x‖ ^ 2 ∂μ) ≤ ∑ i ∈ s, ∑ j ∈ s, p i * p j * K i j := by
  rw [energy s z f h]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have hc := Complex.abs_re_le_norm (z i * conj (z j))
  rw [norm_mul, RCLike.norm_conj] at hc
  gcongr
  · exact mul_nonneg ((norm_nonneg _).trans (hz i hi)) ((norm_nonneg _).trans (hz j hj))
  · exact hc.trans (mul_le_mul (hz i hi) (hz j hj) (norm_nonneg _) ((norm_nonneg _).trans (hz i hi)))
  · exact hp i hi j hj

end Response
end FlagRecovery.Records
