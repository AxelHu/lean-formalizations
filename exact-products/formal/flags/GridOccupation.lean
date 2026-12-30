import BlockVisits
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed

/-! The fraction of visits to a growing interval has summable means
along powers of sixteen. A pathwise conclusion needs no mixing rate. -/

noncomputable section
namespace FlagRecovery.Occupation
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {A v C B : ℝ} {l : ℕ}

theorem paths {F : ℕ → Ω → ℝ} (pos : ∀ k x, 0 ≤ F k x)
    (int : ∀ k, Integrable (F k) μ) (hel : Summable fun k => ∫ x, F k x ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 0) := by
  let G := fun k x => ENNReal.ofReal (F k x)
  have m : ∀ k, AEMeasurable (G k) μ := fun i => (int i).aemeasurable.ennreal_ofReal
  have fin : (∫⁻ x, ∑' k, G k x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum m]
    have eq (k : ℕ) : (∫⁻ x, G k x ∂μ) = ENNReal.ofReal (∫ x, F k x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (int k) (Eventually.of_forall (pos k))).symm
    simp_rw [eq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg (pos k)) hel]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum m) fin] with x hx
  have he := ENNReal.summable_toReal hx.ne
  have eq (k : ℕ) : (G k x).toReal = F k x := ENNReal.toReal_ofReal (pos k x)
  simp_rw [eq] at he
  exact he.tendsto_atTop_zero

omit m₀ in
theorem square_bound (k l : ℕ) :
    Real.sqrt ((16:ℝ)^k+l) ≤ (l+1 : ℝ)*4^k := by
  rw [Real.sqrt_le_iff, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  constructor
  · positivity
  · norm_num
    have h : (1:ℝ) ≤ 16^k := one_le_pow₀ (by norm_num)
    have hp : 0 ≤ (l:ℝ) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h hp, mul_nonneg (sq_nonneg (l:ℝ))
      (show (0:ℝ) ≤ 16^k by positivity),hp]

namespace Blocks
variable [IsProbabilityMeasure μ] (h : Blocks μ X l v C B)
include h

theorem mesh_bound (ap : 0 < A) (vp : 0 < v) (bp : 0 ≤ B)
    (large : 2*C ≤ v * A^2) (k : ℕ) :
    (∫ x, visits X (16^k) (A * 2^k) x / (16:ℝ)^k ∂μ) ≤
      ((l:ℝ) * 4 * A * B * (l+1) / (v/2)) * ((1:ℝ)/2)^k := by
  rw [integral_div]
  have ha : A ≤ A*2^k := le_mul_of_one_le_right ap.le (one_le_pow₀ (by norm_num))
  have b := h.expectation (16^k) (show 0 < A*2^k from by positivity)
    (large.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le ha 2) vp.le)) bp
  push_cast at b
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (half_pos vp)
  refine b.trans ?_
  calc
    _ ≤ (l:ℝ) * (4*(A*2^k) * (B*((l+1:ℝ)*4^k))) := by
      gcongr
      exact square_bound k l
    _ = _ := by
      rw [div_pow,one_pow]
      have id : (16:ℝ)^k = 2^k * 4^k * 2^k := by
        rw [← mul_pow,← mul_pow]
        norm_num
      rw [id]
      field_simp

theorem mesh (ap : 0 < A) (vp : 0 < v) (bp : 0 ≤ B)
    (large : 2*C ≤ v * A^2) :
    ∀ᵐ x ∂μ, Tendsto (fun k : ℕ => visits X (16^k) (A*2^k) x / (16:ℝ)^k)
      atTop (𝓝 0) := by
  have p : ∀ (k : ℕ) (x : Ω), 0 ≤ visits X (16^k) (A*2^k) x / (16:ℝ)^k :=
    fun k x => div_nonneg (nonnegative _ _ _ _) (by positivity)
  apply paths p (fun k => (h.finite _ _).div_const _)
  exact Summable.of_nonneg_of_le (fun k => integral_nonneg (p k))
    (h.mesh_bound ap vp bp large)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)

end Blocks
end FlagRecovery.Occupation
