module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel

/-!
# The Gram correction and its vanishing

For a partition of identity by Gram matrices, twice the proposed metric
dominates twice each piece.  Its trace defect is a sum of squared cross
terms.  Vanishing of the two defects for a family and its adjoint forces
the unweighted sum of the matrices to be an isometry in both directions.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Gram

open Matrix Finset
open scoped Matrix
variable {ι m n K : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n]
    [CommRing K] [StarRing K] [DecidableEq n]

def twice (M : ι → Matrix n n K) := 1 + ∑ z, M z * M z

omit [StarRing K] in
/-- This polynomial identity is valid even without positivity. -/
theorem twice_sub (M : ι → Matrix n n K) (y : ι) :
    twice M - (M y + M y) =
      (1 - M y) * (1 - M y) + ∑ z ∈ univ.erase y, M z * M z := by
  unfold twice
  rw [← add_sum_erase univ (fun z => M z * M z) (mem_univ y)]
  simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one]
  abel

variable [PartialOrder K] [StarOrderedRing K] [IsOrderedAddMonoid K]

theorem dominates (M : ι → Matrix n n K) (hM : ∀ z, (M z).IsHermitian) (y : ι) :
    (twice M - (M y + M y)).PosSemidef := by
  have hs {A : Matrix n n K} (ha : A.IsHermitian) : (A * A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [ha.eq] at h
  rw [twice_sub]
  exact (hs (isHermitian_one.sub (hM y))).add
    (posSemidef_sum _ (fun z _ => hs (hM z)))

def defect (A : ι → Matrix m n K) : K :=
  ∑ y, ((A y)ᴴ * A y * (1 - (A y)ᴴ * A y)).trace

omit [DecidableEq ι] [DecidableEq n] [PartialOrder K] [StarOrderedRing K]
  [IsOrderedAddMonoid K] in
theorem cross_trace (U V : Matrix m n K) :
    (Uᴴ * U * (Vᴴ * V)).trace = ((U * Vᴴ)ᴴ * (U * Vᴴ)).trace := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [trace_mul_cycle' (Uᴴ * U) Vᴴ V]
  simp only [Matrix.mul_assoc]

omit [PartialOrder K] [StarOrderedRing K] [IsOrderedAddMonoid K] in
theorem defect_sum (A : ι → Matrix m n K) (h : ∑ y, (A y)ᴴ * A y = 1) :
    defect A = ∑ y, ∑ z ∈ univ.erase y, ((A y * (A z)ᴴ)ᴴ * (A y * (A z)ᴴ)).trace := by
  unfold defect
  refine sum_congr rfl ?_
  intro y _
  have hc : 1 - (A y)ᴴ * A y = ∑ z ∈ univ.erase y, (A z)ᴴ * A z := by
    have he := add_sum_erase univ (fun z => (A z)ᴴ * A z) (mem_univ y)
    rw [h] at he
    exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans he).symm
  rw [hc, Matrix.mul_sum, trace_sum]
  exact sum_congr rfl (fun z _ => cross_trace (A y) (A z))

variable [IsProperStar K]

theorem no_cross_iff (A : ι → Matrix m n K) (h : ∑ y, (A y)ᴴ * A y = 1) :
    defect A = 0 ↔ ∀ y z, z ≠ y → A y * (A z)ᴴ = 0 := by
  have hp (U : Matrix m m K) : 0 ≤ (Uᴴ * U).trace :=
    (posSemidef_conjTranspose_mul_self U).trace_nonneg
  rw [defect_sum A h, sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (fun j _ => hp (A i * (A j)ᴴ)))]
  simp only [mem_univ, forall_const, sum_eq_zero_iff_of_nonneg
    (fun j _ => hp (A _ * (A j)ᴴ)), trace_conjTranspose_mul_self_eq_zero_iff,
    mem_erase, and_true]

omit [DecidableEq ι] [DecidableEq n] [PartialOrder K] [StarOrderedRing K]
  [IsOrderedAddMonoid K] [IsProperStar K] [Fintype m] in
theorem sum_cross (A : ι → Matrix m n K) (h : ∀ y z, z ≠ y → A y * (A z)ᴴ = 0) :
    (∑ y, A y) * (∑ y, A y)ᴴ = ∑ y, A y * (A y)ᴴ := by
  classical
  rw [conjTranspose_sum, Matrix.sum_mul]
  refine sum_congr rfl ?_
  intro y _
  rw [Matrix.mul_sum, sum_eq_single y]
  · exact fun z _ hne => h _ _ hne
  · simp

theorem contraction_gram [DecidableEq m] (A : ι → Matrix m n K)
    (h : ∑ y, (A y)ᴴ * A y = 1) (h' : ∑ y, A y * (A y)ᴴ = 1)
    (hz : defect A = 0) (hz' : defect (fun y => (A y)ᴴ) = 0) :
    (∑ y, A y) * (∑ y, A y)ᴴ = 1 ∧ (∑ y, A y)ᴴ * (∑ y, A y) = 1 := by
  refine ⟨(sum_cross A ((no_cross_iff A h).mp hz)).trans h', ?_⟩
  have hi : ∑ y, ((A y)ᴴ)ᴴ * (A y)ᴴ = 1 := by simpa using h'
  have he := sum_cross (fun y => (A y)ᴴ) ((no_cross_iff _ hi).mp hz')
  rw [← conjTranspose_sum, conjTranspose_conjTranspose] at he
  exact he.trans (by simpa using h)

end TriplePrice.Gram
