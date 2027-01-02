import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

noncomputable section
open Matrix Finset
namespace FiniteWhitney
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {X : Matrix ι κ ℝ} {δ : ℝ}

/-- Observation matrix with noise variance δ. -/
def gram (X : Matrix ι κ ℝ) (δ : ℝ) : Matrix ι ι ℝ :=
  X * Xᵀ + δ • (1 : Matrix ι ι ℝ)

lemma gram_pos (hδ : 0 < δ) (X : Matrix ι κ ℝ) : (gram X δ).PosDef := by
  have h := posSemidef_self_mul_conjTranspose X
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact (PosDef.one.smul hδ).posSemidef_add h

/-- Hilbert norm of the coefficients augmented by the scaled samples. -/
def cost (X : Matrix ι κ ℝ) (δ : ℝ) (u v : κ → ℝ) : ℝ :=
  u ⬝ᵥ v + δ⁻¹ * ((X *ᵥ u) ⬝ᵥ (X *ᵥ v))

/-- Residual vector for the functional u. -/
def residual (X : Matrix ι κ ℝ) (δ : ℝ) (u : κ → ℝ) : κ → ℝ :=
  u - Xᵀ *ᵥ ((gram X δ)⁻¹ *ᵥ (X *ᵥ u))

omit [DecidableEq ι] in
theorem cost_nonneg (hδ : 0 < δ) (X : Matrix ι κ ℝ) (v : κ → ℝ) :
    0 ≤ cost X δ v v := by
  unfold cost dotProduct
  exact add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _)
    (mul_nonneg (inv_nonneg.mpr hδ.le) (sum_nonneg fun _ _ => mul_self_nonneg _))

omit [DecidableEq ι] in
lemma cost_sq (hδ : 0 < δ) (X : Matrix ι κ ℝ) (v w : κ → ℝ) :
    cost X δ v w ^ 2 ≤ cost X δ v v * cost X δ w w := by
  have hvw : cost X δ w v = cost X δ v w := by
    unfold cost
    rw [dotProduct_comm w, dotProduct_comm (X *ᵥ w)]
  have h : ∀ r : ℝ, 0 ≤ cost X δ v v - 2 * r * cost X δ v w + r ^ 2 * cost X δ w w := by
    intro r
    have h₀ := cost_nonneg hδ X (v - r • w)
    have keq : cost X δ (v - r • w) (v - r • w) =
        cost X δ v v - r * cost X δ v w - r * cost X δ w v + r ^ 2 * cost X δ w w := by
      simp only [cost, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [keq, hvw] at h₀
    linarith
  by_cases hw : w = 0
  · simp [hw, cost]
  have hwpos : 0 < cost X δ w w := by
    have hd : 0 < w ⬝ᵥ w := lt_of_le_of_ne
      (show 0 ≤ w ⬝ᵥ w from sum_nonneg fun _ _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hw))
    exact add_pos_of_pos_of_nonneg hd
      (mul_nonneg (inv_nonneg.mpr hδ.le) (sum_nonneg fun _ _ => mul_self_nonneg _))
  have he := h (cost X δ v w / cost X δ w w)
  field_simp at he
  linarith

lemma sample_residual (hδ : 0 < δ) (X : Matrix ι κ ℝ) (u : κ → ℝ) :
    X *ᵥ residual X δ u = δ • ((gram X δ)⁻¹ *ᵥ X *ᵥ u) := by
  have hu := (isUnit_iff_isUnit_det _).mp (gram_pos hδ X).isUnit
  have hp : gram X δ *ᵥ (gram X δ)⁻¹ *ᵥ X *ᵥ u = X *ᵥ u := by
    rw [mulVec_mulVec _ (gram X δ), mul_nonsing_inv _ hu, one_mulVec]
  have hp' : (X * Xᵀ) *ᵥ ((gram X δ)⁻¹ *ᵥ X *ᵥ u) +
      δ • ((gram X δ)⁻¹ *ᵥ X *ᵥ u) = X *ᵥ u := by
    unfold gram at *
    rwa [add_mulVec, smul_mulVec, one_mulVec] at hp
  unfold residual
  rw [mulVec_sub, mulVec_mulVec _ X Xᵀ]
  exact sub_eq_iff_eq_add'.mpr hp'.symm

theorem cost_represents (hδ : 0 < δ) (X : Matrix ι κ ℝ) (u v : κ → ℝ) :
    cost X δ (residual X δ u) v = u ⬝ᵥ v := by
  rw [cost, sample_residual hδ, smul_dotProduct, smul_eq_mul, inv_mul_cancel_left₀ hδ.ne']
  unfold residual
  rw [sub_dotProduct, mulVec_transpose, dotProduct_mulVec]
  ring

/-- Exact scalar error of ridge recovery, in quadratic form. -/
def gap (X : Matrix ι κ ℝ) (δ : ℝ) (u : κ → ℝ) : ℝ :=
  u ⬝ᵥ (residual X δ u)

theorem gap_nonneg (hδ : 0 < δ) (X : Matrix ι κ ℝ) (u : κ → ℝ) :
    0 ≤ gap X δ u := by
  rw [gap, ← cost_represents hδ X u]
  exact cost_nonneg hδ X _

theorem gap_controls (hδ : 0 < δ) (X : Matrix ι κ ℝ) (u c : κ → ℝ) :
    (u ⬝ᵥ c)^2 ≤ gap X δ u * cost X δ c c := by
  have h := cost_sq hδ X (residual X δ u) c
  rw [cost_represents hδ, cost_represents hδ] at h
  exact h

theorem gap_le_iff (hδ : 0 < δ) (X : Matrix ι κ ℝ) (u : κ → ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    gap X δ u ≤ s ↔ ∀ c : κ → ℝ, (u ⬝ᵥ c)^2 ≤ s * cost X δ c c := by
  refine ⟨fun h c => (gap_controls hδ X u c).trans
    (mul_le_mul_of_nonneg_right h (cost_nonneg hδ X c)), fun h => ?_⟩
  have hv := h (residual X δ u)
  rw [cost_represents hδ, pow_two] at hv
  by_contra! hgt
  have hpos := hs.trans_lt hgt
  exact (not_lt_of_ge hv) (mul_lt_mul_of_pos_right hgt hpos)

end FiniteWhitney
