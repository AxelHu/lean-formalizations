import MahlerCurves.Columns

/-! Degree shifts are exact isometries when the target interval
contains the shifted source interval. They preserve point relations. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

variable {N j : ℕ}

def translateCol (N j : ℕ) (v : Column n) : Column N :=
  WithLp.toLp 2 fun i : Fin N => (X ^ j * col n v).coeff i

theorem translate_high (x : Column n) {k : ℕ} (h : n+j ≤ k) :
    (X ^ j * col n x).coeff k = 0 := by
  rw [coeff_X_pow_mul', if_pos (by omega)]
  exact col_high x (by omega)

theorem translate_eq (x : Column n) (h : n+j ≤ N) :
    col N (translateCol N j x) = X ^ j * col n x := by
  ext k
  by_cases hk : k < N
  · exact col_coeff _ (⟨k,hk⟩ : Fin N)
  · rw [col_high _ (le_of_not_gt hk),translate_high x (by omega)]

theorem translate_integral {x : Column n} (h : x ∈ integral _) (N j : ℕ) :
    translateCol N j x ∈ integral _ := by
  intro i
  obtain ⟨f,hf⟩ := col_integer h
  exact ⟨(X ^ j * f).coeff i, by
    change (X ^ j * col n x).coeff i = _
    rw [← hf, ← Polynomial.map_X (Int.castRingHom ℝ), ← Polynomial.map_pow,
      ← Polynomial.map_mul,coeff_map]; rfl⟩

theorem translate_norm (x : Column n) (h : n+j ≤ N) :
    ‖translateCol N j x‖^2 = ‖x‖^2 := by
  let p := X ^ j * col n x
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin N, (p.coeff i)^2 = _
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i ^ 2) N]
  have he : ∀ k, ∑ i ∈ Finset.range (j+n+k), p.coeff i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    intro k
    rw [Finset.sum_range_add,Finset.sum_range_add]
    have hu : ∑ i ∈ Finset.range j, p.coeff i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      simp [p,coeff_X_pow_mul',hi.not_ge]
    have ht : ∑ i ∈ Finset.range k, p.coeff (j+n+i) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [show p.coeff (j+n+i) = 0 from translate_high x (by omega)]
      norm_num
    rw [hu,ht,zero_add,add_zero,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_comm j i.val,show p = X ^ j * col n x from rfl,coeff_X_pow_mul,col_coeff]
  simpa only [Nat.add_sub_of_le (show j+n ≤ N by omega)] using he (N-(j+n))

def shift (n N j : ℕ) : Plane n →ₗ[ℝ] Plane N where
  toFun v := pair (translateCol N j (fstC n v)) (translateCol N j (sndC n v))
  map_add' x y := by
    ext i
    cases i <;> simp [pair,translateCol,mul_add]
  map_smul' c x := by
    ext i
    cases i <;> simp [pair,translateCol,coeff_smul]

theorem shift_first (v : Plane n) (h : n+j ≤ N) :
    Acol N (shift n N j v) = X ^ j * Acol n v := translate_eq _ h

theorem shift_second (v : Plane n) (h : n+j ≤ N) :
    Bcol N (shift n N j v) = X ^ j * Bcol n v := translate_eq _ h

theorem shift_norm (h : n+j ≤ N) (v : Plane n) :
    ‖shift n N j v‖ ≤ ‖v‖ := by
  have he : ‖shift n N j v‖^2 = ‖v‖^2 := by
    rw [pair_square,pair_square v]
    exact congrArg₂ (· + ·) (translate_norm (fstC n v) h) (translate_norm (sndC n v) h)
  nlinarith [norm_nonneg v]

theorem shift_mem {x y : ℝ} {v : Plane n} (hv : v ∈ kernel n x y) (h : n+j ≤ N) :
    shift n N j v ∈ kernel N x y := by
  obtain ⟨hi,he⟩ := kernel_mem.mp hv
  rw [kernel_mem,pair_int,shift_first _ h,shift_second _ h]
  refine ⟨⟨translate_integral ((pair_int v).mp hi).1 _ _,
    translate_integral ((pair_int v).mp hi).2 _ _⟩,?_⟩
  rw [eval_mul,eval_mul,mul_assoc,← mul_add,he,mul_zero]

end MahlerCurves
