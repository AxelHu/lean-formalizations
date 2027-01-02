module
public import TriplePrice.WeightedRows
public import TriplePrice.AnchorColumns

/-!
# Weighted minor bounds with a measured loss

The same ordered column expansion works for arbitrary dimensions, repeated
indices and real height shifts. We apply the non-Archimedean inequality only
to a sum that has been shown nonzero.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Matrix Finset
open scoped Matrix

variable {K m n l : Type*} [Field K] {k : ℕ}

def Filtered (w : Value K) (A : Matrix m n K) (a : m → ℝ) (b : n → ℝ) (ε : ℝ) :=
  ∀ i j, A i j ≠ 0 → b j - ε ≤ w.v (A i j) + a i

def Lower (w : Value K) (M : Matrix m n K) (a : m → ℝ) (b : n → ℝ) (k : ℕ) (p : ℝ) :=
  ∀ (s : Fin k → m) (t : Fin k → n), (M.submatrix s t).det ≠ 0 →
    p ≤ w.v (M.submatrix s t).det + (∑ i, a (s i)) - ∑ i, b (t i)

theorem Value.product (w : Value K) {ι : Type*} (s : Finset ι) (x : ι → K)
    (hn : ∏ i ∈ s, x i ≠ 0) : w.v (∏ i ∈ s, x i) = ∑ i ∈ s, w.v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert i s hi ih =>
    rw [prod_insert hi] at hn ⊢
    rw [sum_insert hi, w.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      ih (right_ne_zero_of_mul hn)]

variable {w : Value K} {M : Matrix m n K} {a : m → ℝ} {b : n → ℝ}
variable {d : l → ℝ} {p ε : ℝ}

theorem Lower.transpose (h : Lower w M a b k p) : Lower w Mᵀ (-b) (-a) k p := by
  intro s t hn
  rw [← transpose_submatrix, det_transpose] at hn ⊢
  simp only [Pi.neg_apply, sum_neg_distrib]
  linarith [h t s hn]

theorem Filtered.transpose (h : Filtered w M a b ε) : Filtered w Mᵀ (-b) (-a) ε := by
  intro i j hn
  simp only [Pi.neg_apply, transpose_apply] at hn ⊢
  linarith [h j i hn]

theorem Lower.right [Fintype n] {A : Matrix n l K}
    (h : Lower w M a b k p) (ha : Filtered w A b d ε) :
    Lower w (M*A) a d k (p - k * ε) := by
  intro s t hn
  have he : (M*A).submatrix s t = M.submatrix s id * A.submatrix id t := rfl
  rw [he, Corner.expand] at hn ⊢
  obtain ⟨r, _, hr, hv⟩ := w.term _ _ hn
  have hd := left_ne_zero_of_mul hr
  have hm := right_ne_zero_of_mul hr
  rw [w.mul hd hm, w.product _ _ hm] at hv
  have hb := sum_le_sum (s := univ) (fun i hi =>
    ha (r i) (t i) (prod_ne_zero_iff.mp hm i hi))
  rw [sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hb
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp, submatrix_apply, id_eq] at hv hd ⊢
  linarith only [hv, hb, h s r hd]

theorem Lower.left [Fintype m] {A : Matrix l m K}
    (h : Lower w M a b k p) (ha : Filtered w A d a ε) :
    Lower w (A*M) d b k (p - k * ε) := by
  have ht : Lower w (Mᵀ*Aᵀ) (-b) (-d) k (p - k * ε) :=
    Lower.right (Lower.transpose h) (Filtered.transpose ha)
  have hg : Lower w (Mᵀ*Aᵀ)ᵀ (- -d) (- -b) k (p - k * ε) := Lower.transpose ht
  simpa only [neg_neg, transpose_mul, transpose_transpose] using hg

end TriplePrice.Profile
