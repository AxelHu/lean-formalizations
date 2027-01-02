import FWVariational
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
open Matrix Finset
namespace FiniteWhitney

open scoped Kronecker

variable {σ κ τ J : Type*}

def blockRow (a : σ → ℝ) (A : Matrix τ κ ℝ) : Matrix τ (σ × κ) ℝ :=
  .of fun i p => a p.1 * A i p.2

variable [Fintype σ] [Fintype κ] [Fintype τ] [DecidableEq τ]

def compressDemand (a : σ → ℝ) (l : σ × κ → ℝ) : κ → ℝ :=
  fun k => ∑ i, l (i,k) * a i

omit [Fintype τ] [DecidableEq τ] in
theorem blockRow_action (a : σ → ℝ) (A : Matrix τ κ ℝ) (l : σ × κ → ℝ) :
    blockRow a A *ᵥ l = A *ᵥ compressDemand a l := by
  funext i
  simp only [mulVec, dotProduct, compressDemand, blockRow, of_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype σ] [Fintype κ] [DecidableEq τ] in
theorem blockRow_factor (a : σ → ℝ) (A : Matrix τ κ ℝ) (G : Matrix τ τ ℝ) :
    vecMulVec a a ⊗ₖ (Aᵀ * G * A) = (blockRow a A)ᵀ * G * blockRow a A := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [kronecker_apply, vecMulVec_apply, Matrix.mul_apply, transpose_apply,
    blockRow, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Fintype J]

def labelledTest (a : J → σ → ℝ) (A : Matrix τ κ ℝ) (G : J → Matrix τ τ ℝ) :
    Matrix (σ × κ) (σ × κ) ℝ :=
  ∑ j, vecMulVec (a j) (a j) ⊗ₖ (Aᵀ * (G j)⁻¹ * A)

theorem labelledTest_quadratic (a : J → σ → ℝ) (A : Matrix τ κ ℝ)
    (G : J → Matrix τ τ ℝ) (l : σ × κ → ℝ) :
    l ⬝ᵥ (labelledTest a A G *ᵥ l) =
      ∑ j, let y := A *ᵥ compressDemand (a j) l
           y ⬝ᵥ ((G j)⁻¹ *ᵥ y) := by
  rw [labelledTest, sum_mulVec, dotProduct_sum]
  apply sum_congr rfl
  intro j _
  rw [blockRow_factor]
  simp only [← mulVec_mulVec, dotProduct_mulVec l (blockRow (a j) A)ᵀ,
    vecMul_transpose, blockRow_action]

theorem labelledTest_hermitian (a : J → σ → ℝ) (A : Matrix τ κ ℝ)
    {G : J → Matrix τ τ ℝ} (hg : ∀ j, (G j).PosDef) :
    (labelledTest a A G).IsHermitian := by
  unfold IsHermitian labelledTest
  rw [conjTranspose_sum]
  apply sum_congr rfl
  intro j _
  rw [blockRow_factor]
  have h := (hg j).inv.posSemidef.conjTranspose_mul_mul_same (blockRow (a j) A)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.isHermitian.eq

omit [Fintype σ] [Fintype κ] in
theorem demand_hermitian (y : σ × κ → ℝ) : (vecMulVec y y).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem demand_quadratic (y l : σ × κ → ℝ) :
    l ⬝ᵥ (vecMulVec y y *ᵥ l) = (y ⬝ᵥ l)^2 := by
  have h : vecMulVec y y *ᵥ l = (y ⬝ᵥ l) • y := by
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h, dotProduct_smul, smul_eq_mul, dotProduct_comm l y, pow_two]

/-- Equivalence of the finite PSD condition with the simultaneous
demand inequalities, using the row-first order on pairs. -/
theorem labelledTest_iff (a : J → σ → ℝ) (A : Matrix τ κ ℝ)
    {G : J → Matrix τ τ ℝ} (hg : ∀ j, (G j).PosDef) (y : σ × κ → ℝ) :
    (labelledTest a A G - vecMulVec y y).PosSemidef ↔
    ∀ l : σ × κ → ℝ, (y ⬝ᵥ l)^2 ≤
      ∑ j, let v := A *ᵥ compressDemand (a j) l
           v ⬝ᵥ ((G j)⁻¹ *ᵥ v) := by
  constructor
  · intro h l
    have hz := h.dotProduct_mulVec_nonneg l
    rwa [star_trivial, sub_mulVec, dotProduct_sub, demand_quadratic,
      labelledTest_quadratic, sub_nonneg] at hz
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      ((labelledTest_hermitian a A hg).sub (demand_hermitian y)) ?_
    intro l
    rw [star_trivial, sub_mulVec, dotProduct_sub, demand_quadratic,
      labelledTest_quadratic, sub_nonneg]
    exact h l

end FiniteWhitney
