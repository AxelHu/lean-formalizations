module
public import TriplePrice.WeightedRows
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Finite ground-field splitting choices from polynomial rows

Extract coefficients after multiplying a matrix by a constant vector.
Cancellations occur inside each coefficient. Every weight on the resulting
monomials uses a member of the same finite set of ground-field matrices.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile

open Finset Matrix MvPolynomial Function
open scoped Matrix

variable {I J σ K : Type*} [Field K] [Fintype I]

def polyRows (P : Matrix J I (MvPolynomial σ K)) (x : I → K) (i : J) :=
  ∑ j, C (x j) * P i j

theorem polyRows_coeff (P : Matrix J I (MvPolynomial σ K)) (x : I → K) (i : J)
    (m : σ →₀ ℕ) :
    (polyRows P x i).coeff m = ∑ j, (P i j).coeff m * x j := by
  unfold polyRows
  rw [MvPolynomial.coeff_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul, mul_comm]

variable [Fintype J] [DecidableEq I]

/-- Finite lists are chosen even before the row and monomial weights.
The comparison with a threshold also covers the zero vector. -/
theorem coefficient_split (P : Matrix J I (MvPolynomial σ K)) (hinj : Injective (polyRows P)) :
    ∃ S : Finset (Matrix I I K), ∀ (w : Value K) (a : J → (σ →₀ ℕ) → ℝ),
      ∃ B ∈ S, B.det ≠ 0 ∧ ∃ u : I → ℝ, ∀ (x : I → K) (c : ℝ),
        (∀ i m, (polyRows P x i).coeff m ≠ 0 →
          c ≤ w.v ((polyRows P x i).coeff m) + a i m) ↔
        ∀ j, (B *ᵥ x) j ≠ 0 → c ≤ w.v ((B *ᵥ x) j) + u j := by
  classical
  let s := univ.biUnion fun e : J × I => (P e.1 e.2).support
  let D := J × ↥s
  let A : Matrix D I K := Matrix.of fun r j => (P r.1 j).coeff r.2.val
  have he (x : I → K) (i : J) (m : ↥s) :
      (polyRows P x i).coeff m.val = (A *ᵥ x) (i, m) := polyRows_coeff P x i m.val
  have hn (x : I → K) (i : J) (m : σ →₀ ℕ) (hm : m ∉ s) :
      (polyRows P x i).coeff m = 0 := by
    rw [polyRows_coeff]
    refine sum_eq_zero fun j _ => ?_
    have hz : (P i j).coeff m = 0 := by
      by_contra h
      exact hm (mem_biUnion.mpr ⟨(i,j), mem_univ _, mem_support_iff.mpr h⟩)
    rw [hz, zero_mul]
  have hA : Injective A.mulVec := by
    intro x y hxy
    apply hinj
    funext i
    apply MvPolynomial.ext
    intro m
    by_cases hm : m ∈ s
    · exact (he x i ⟨m,hm⟩).trans ((congrFun hxy _).trans (he y i ⟨m,hm⟩).symm)
    · rw [hn _ _ _ hm, hn _ _ _ hm]
  refine ⟨univ.image (fun f : I → D => A.submatrix f id), fun w a => ?_⟩
  let g : D → ℝ := fun r => a r.1 r.2.val
  obtain ⟨f, hf, h⟩ := weighted_rows w A hA g
  refine ⟨A.submatrix f id, mem_image_of_mem _ (mem_univ f), hf, g ∘ f, fun x c => ?_⟩
  change _ ↔ ∀ j, (A *ᵥ x) (f j) ≠ 0 → c ≤ w.v ((A *ᵥ x) (f j)) + g (f j)
  rw [← h x c]
  constructor
  · rintro H ⟨i, m⟩
    rw [← he]
    exact H i m.val
  · intro H i m hm
    have hs : m ∈ s := by
      by_contra he'
      exact hm (hn x i m he')
    have ht := H (i, ⟨m,hs⟩)
    rw [← he] at ht
    exact ht hm

end TriplePrice.Profile
