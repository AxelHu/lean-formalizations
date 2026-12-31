import MahlerCurves.Gram

/-! The Gram determinant is multiplicative in a basis and the
orthogonal residual of a complementary family. -/

noncomputable section
namespace MahlerCurves
open Matrix Submodule
open scoped Matrix RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem sqVol_change [DecidableEq ι] (v w : ι → E) (A : Matrix ι ι ℝ)
    (h : ∀ i, v i = ∑ j, A i j • w j) :
    sqVol v = A.det ^ 2 * sqVol w := by
  have he : Matrix.gram ℝ v = A * Matrix.gram ℝ w * Aᵀ := by
    ext i j
    simp only [Matrix.gram_apply, h, inner_sum, sum_inner, real_inner_smul_right,
      real_inner_smul_left, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sqVol_eq, sqVol_eq, he, det_mul, det_mul, det_transpose]
  ring

theorem integral_change {v w : ι → E}
    (hs : ∀ i, v i ∈ span ℤ (Set.range w))
    (hv : 0 < sqVol v) : sqVol w ≤ sqVol v := by
  classical
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℤ).mp (hs i)
  let A := Matrix.of c
  let B := (Int.castRingHom ℝ).mapMatrix A
  have h : ∀ i, v i = ∑ j, B i j • w j := by
    intro i
    simpa [B,A,Int.cast_smul_eq_zsmul] using (hc i).symm
  have he := sqVol_change v w B h
  have hd : B.det = (A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  rw [hd] at he
  have hp : A.det ≠ 0 := by
    intro hh
    rw [hh] at he
    simp at he
    exact hv.ne' he
  have hs' : (1 : ℝ) ≤ (A.det : ℝ)^2 := by
    exact_mod_cast (show (1 : ℤ) ≤ A.det^2 by
      have : 0 < A.det^2 := sq_pos_of_ne_zero hp
      omega)
  rw [he]
  exact le_mul_of_one_le_left (sqVol_nonneg w) hs'

theorem sqVol_orthogonal (v : ι → E) (w z : κ → E)
    (hsub : ∀ j, w j - z j ∈ span ℝ (Set.range v))
    (horth : ∀ i j, ⟪v i,z j⟫ = 0) :
    sqVol (Sum.elim v w) = sqVol v * sqVol z := by
  classical
  choose c hc using fun j => (mem_span_range_iff_exists_fun ℝ).mp (hsub j)
  let A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 (Matrix.of c) 1
  have ha : A.det = 1 := by simp [A]
  have ht : ∀ i, Sum.elim v w i = ∑ j, A i j • Sum.elim v z j := by
    intro i
    cases i with
    | inl i => simp [Fintype.sum_sum_type,A,Matrix.one_apply]
    | inr j =>
      simp [Fintype.sum_sum_type,A,Matrix.one_apply,hc]
  have hg : Matrix.gram ℝ (Sum.elim v z) =
      Matrix.fromBlocks (Matrix.gram ℝ v) 0 0 (Matrix.gram ℝ z) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.gram_apply, horth]
    rw [real_inner_comm,horth]
  rw [sqVol_change _ _ A ht,ha,one_pow,one_mul,sqVol_eq,hg,
    det_fromBlocks_zero₁₂,sqVol_eq,sqVol_eq]

theorem sqVol_one (x : E) : sqVol (fun _ : Unit => x) = ‖x‖^2 := by
  rw [sqVol_eq, det_unique, gram_apply,real_inner_self_eq_norm_sq]

end MahlerCurves
