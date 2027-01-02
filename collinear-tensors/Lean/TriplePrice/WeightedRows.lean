module
public import TriplePrice.ColumnExchange
public import TriplePrice.Corner
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Restricting a weighted minimum of linear forms

One weighted minimum determinant gives a square basis of forms inducing
the entire height, simultaneously on all vectors. The candidate matrices
are independent of the weights. No completion or compactness is used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Matrix Function
open scoped Matrix

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Injectivity gives a nonsingular square row minor. -/
theorem row_minor [Fintype J] (A : Matrix J I K) (hinj : Injective A.mulVec) :
    ∃ f : I → J, (frame Aᵀ f).det ≠ 0 := by
  classical
  have hker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective hker
  have h : g.toMatrix' * A = 1 := by
    apply Matrix.mulVecLin_injective
    rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', hg, mulVecLin_one]
  have ht : Aᵀ * g.toMatrix'ᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have hn : (Aᵀ * g.toMatrix'ᵀ).det ≠ 0 := by simp [ht]
  rw [Corner.expand] at hn
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨f, left_ne_zero_of_mul hf⟩

theorem cramer_rows (A : Matrix J I K) (f : I → J) (i : J) (x : I → K) :
    (frame Aᵀ f).det * (A *ᵥ x) i =
      ∑ j, (frame Aᵀ (update f j i)).det * (A *ᵥ x) (f j) := by
  let M := frame Aᵀ f
  have h := congrArg (fun u : I → K => x ⬝ᵥ u) (mulVec_cramer M (A i))
  change x ⬝ᵥ (M *ᵥ M.cramer (A i)) = x ⬝ᵥ (M.det • A i) at h
  rw [dotProduct_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x (A i)] at h
  change M.det * (A i ⬝ᵥ x) = _
  rw [← h]
  unfold dotProduct
  apply sum_congr rfl
  intro j _
  rw [frame_update, mul_comm]
  change M.cramer (A i) j * (∑ k, x k * A (f j) k) =
    (M.updateCol j (A i)).det * ∑ k, A (f j) k * x k
  simp [cramer_apply, mul_comm]

/-- All inequalities on unselected rows follow from those on the chosen
ones. This is the actual change of splitting coordinates. -/
theorem weighted_rows [Fintype J] (w : Value K) (A : Matrix J I K)
    (hinj : Injective A.mulVec) (a : J → ℝ) :
    ∃ f : I → J, (A.submatrix f id).det ≠ 0 ∧ ∀ (x : I → K) (c : ℝ),
      (∀ i, (A *ᵥ x) i ≠ 0 → c ≤ w.v ((A *ᵥ x) i) + a i) ↔
      (∀ j, (A *ᵥ x) (f j) ≠ 0 → c ≤ w.v ((A *ᵥ x) (f j)) + a (f j)) := by
  classical
  let S := univ.filter fun f => (frame Aᵀ f).det ≠ 0
  obtain ⟨f₀, hf₀⟩ := row_minor A hinj
  have hs : S.Nonempty := ⟨f₀, mem_filter.mpr ⟨mem_univ _, hf₀⟩⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image S (score w Aᵀ a) hs
  have hdet := (mem_filter.mp hf).2
  have hdet' : (A.submatrix f id).det ≠ 0 := by
    rw [← det_transpose, transpose_submatrix]
    exact hdet
  refine ⟨f, hdet', fun x c => ⟨fun h j => h (f j), fun h i hi => ?_⟩⟩
  have he := cramer_rows A f i x
  have hn := mul_ne_zero hdet hi
  rw [he] at hn
  obtain ⟨j, _, hj, hv⟩ := w.term _ _ hn
  have hd := left_ne_zero_of_mul hj
  have hz := right_ne_zero_of_mul hj
  have hm := hmin _ (mem_filter.mpr ⟨mem_univ _, hd⟩)
  rw [← he, w.mul hd hz, w.mul hdet hi] at hv
  unfold score at hm
  linarith only [hv, hm, h j hz, update_total f j i a]

end TriplePrice.Profile
