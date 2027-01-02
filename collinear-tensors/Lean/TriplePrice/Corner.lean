module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A corner minor for two unrelated flags

The middle coordinates of a rectangular product are not ordered by a
common flag.  Selecting the smallest target-minus-source differences
nevertheless removes *all* other intermediate sets in the determinant.
The ring of matrix entries need not be ordered or even a domain.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Corner

open Finset Matrix Function

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Type*} [CommRing A]

omit [DecidableEq κ] in
/-- Expand by the choice of one intermediate index per column. -/
theorem expand (B : Matrix ι κ A) (A₀ : Matrix κ ι A) :
    (B * A₀).det =
      ∑ p : ι → κ, (B.submatrix id p).det * ∏ i, A₀ (p i) i := by
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, id_eq, sum_mul,
    prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [DecidableEq ι] in
/-- Among lists of distinct indices, a cutoff in the differences is optimal.
The equality case only needs the weak inequality for the full sum. -/
theorem selected (e : ι → κ) (he : Injective e)
    (p : ι → κ) (hp : Injective p) (d : κ → R) (t : R)
    (hin : ∀ i, d (e i) ≤ t)
    (hout : ∀ j, j ∉ Set.range e → t < d j)
    (h : ∑ i, d (p i) ≤ ∑ i, d (e i)) :
    ∀ i, p i ∈ Set.range e := by
  let g : κ → R := fun j => min (d j - t) 0
  have hn (j : κ) : g j ≤ 0 := min_le_right _ _
  have lower : ∑ i, g (e i) ≤ ∑ i, g (p i) := by
    rw [← Finset.sum_image he.injOn, ← Finset.sum_image hp.injOn]
    calc
      _ = ∑ i, g i := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        have ho : j ∉ Set.range e := by
          rintro ⟨i, rfl⟩
          exact hj (mem_image_of_mem e (mem_univ i))
        exact min_eq_right (sub_nonneg.mpr (hout _ ho).le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonpos (subset_univ _) (fun j _ _ => hn j)
  intro j
  by_contra hbad
  have hs : ∑ i, g (p i) < ∑ i, (d (p i) - t) :=
    sum_lt_sum (fun _ _ => min_le_left _ _)
      ⟨j, mem_univ j, (hn _).trans_lt (sub_pos.mpr (hout _ hbad))⟩
  have heq : ∑ i, g (e i) = ∑ i, (d (e i) - t) :=
    sum_congr rfl (fun i _ => min_eq_left (sub_nonpos.mpr (hin i)))
  rw [heq, sum_sub_distrib] at lower
  rw [sum_sub_distrib] at hs
  exact (not_lt_of_ge (sub_le_sub h le_rfl)) (lower.trans_lt hs)

/-- The two factors may use different flags. Only the support inequalities
for their own flag enter. The intermediate space may be larger. -/
theorem corner_det (e : ι → κ) (he : Injective e)
    (a b : κ → R) (t : R)
    (hin : ∀ i, b (e i) - a (e i) ≤ t)
    (hout : ∀ j, j ∉ Set.range e → t < b j - a j)
    (B : Matrix ι κ A) (U : Matrix κ ι A)
    (hb : ∀ i j, B i j ≠ 0 → b j ≤ b (e i))
    (ha : ∀ j i, U j i ≠ 0 → a (e i) ≤ a j) :
    (B * U).det = (B.submatrix id e).det * (U.submatrix e id).det := by
  classical
  rw [← Matrix.det_mul, expand, expand]
  symm
  let lift : (ι → ι) → (ι → κ) := fun p => e ∘ p
  have hl : Injective lift := by
    intro p q h
    exact funext fun i => he (congrFun h i)
  refine Fintype.sum_of_injective lift hl _ _ ?_ (fun _ => rfl)
  intro p hp
  by_contra h
  have det_ne : (B.submatrix id p).det ≠ 0 := fun h0 => h (by rw [h0, zero_mul])
  have inj : Injective p := by
    intro i j h0
    by_contra hne
    exact det_ne (det_zero_of_column_eq hne (fun k => by simp [h0]))
  have hua : ∑ i, a (e i) ≤ ∑ i, a (p i) := by
    apply sum_le_sum
    intro i hi
    apply ha
    intro h0
    exact h (mul_eq_zero_of_right _ (Finset.prod_eq_zero hi h0))
  rw [Matrix.det_apply'] at det_ne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero det_ne
  have hub : ∑ i, b (p i) ≤ ∑ i, b (e i) := by
    rw [← Equiv.sum_comp σ (fun i => b (e i))]
    apply sum_le_sum
    intro i hi
    apply hb
    intro h0
    apply hσ
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero hi h0
  have hx := selected e he p inj (fun j => b j - a j) t hin hout (by
    rw [sum_sub_distrib, sum_sub_distrib]
    exact sub_le_sub hub hua)
  apply hp
  choose f hf using hx
  exact ⟨f, funext hf⟩

/-- Principal corner of the transition matrix between two flag bases. -/
theorem principal (e : ι → κ) (he : Injective e)
    (a b : κ → R) (t : R)
    (hin : ∀ i, b (e i) - a (e i) ≤ t)
    (hout : ∀ j, j ∉ Set.range e → t < b j - a j)
    (B U : Matrix κ κ A)
    (hb : ∀ i j, B i j ≠ 0 → b j ≤ b i)
    (ha : ∀ i j, U i j ≠ 0 → a j ≤ a i) :
    ((B * U).submatrix e e).det =
      (B.submatrix e e).det * (U.submatrix e e).det :=
  corner_det e he a b t hin hout (B.submatrix e id) (U.submatrix id e)
    (fun i j => hb (e i) j) (fun j i => ha j (e i))

end TriplePrice.Corner
