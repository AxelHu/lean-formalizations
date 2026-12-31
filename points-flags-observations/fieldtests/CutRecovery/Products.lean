import CutRecovery.Coordinates

/-! # Triangular matrix and inverse coefficients -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace LocalTest.Masked.CutRecovery


section Product

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {K T : Frame n} {s : Fin n → ℝ} {k h : Fin n}

/-- The word has normalized matrix K and signed diagonal s. The equation
is stated without division, so only the actual diagonal must be nonzero. -/
structure Join (U K T : Frame n) (s : Fin n → ℝ) : Prop where
  word : Lower K
  tail : Lower T
  nz : ∀ a, s a ≠ 0
  product : U.val * diagonal s = K.val * diagonal s * T.val

namespace Join
variable (H : Join U K T s)
include H

lemma reverse : U.inv * K.val * diagonal s = diagonal s * T.inv := by
  have h := congrArg (fun A ↦ U.inv * A * T.inv) H.product
  dsimp only at h
  rw [← Matrix.mul_assoc U.inv,U.inv_val,Matrix.one_mul,
    ← Matrix.mul_assoc U.inv,Matrix.mul_assoc _ T.val,T.val_inv,Matrix.mul_one,
    ← Matrix.mul_assoc] at h
  exact h.symm

lemma forward_entry (i j : Fin n) :
    U.val i j = ∑ a, K.val i a * (s a / s j) * T.val a j := by
  have hx := congrArg (fun A ↦ A i j) H.product
  dsimp only at hx
  rw [Matrix.mul_diagonal] at hx
  conv_rhs at hx => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal] at hx
  have hx := (eq_div_iff (H.nz j)).mpr hx
  rw [hx,Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

lemma backward_entry (i j : Fin n) :
    U.inv i j = ∑ a, T.inv i a * (s i / s a) * K.inv a j := by
  have he (a : Fin n) :
      (U.inv * K.val) i a = s i / s a * T.inv i a := by
    have hx := congrArg (fun A ↦ A i a) H.reverse
    dsimp only at hx
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul] at hx
    rw [← mul_div_right_comm,eq_div_iff (H.nz a)]
    exact hx
  have h := congrArg (fun A ↦ A i j)
    (show U.inv * K.val * K.inv = U.inv by rw [Matrix.mul_assoc,K.val_inv,Matrix.mul_one])
  dsimp only at h
  rw [← h,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [he,mul_comm (s i / s a)]

end Join

end Product

section Peel

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

section Sums
variable {z : Fin n → ℝ} {b : ℝ}

lemma total_bound (z : Fin n → ℝ) (h : ∀ i, |z i| ≤ b) :
    |∑ i, z i| ≤ (n:ℝ) * b := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i)

lemma single (k : Fin n) (hb : 0 ≤ b) (h : ∀ i, i ≠ k → |z i| ≤ b) :
    |(∑ i, z i) - z k| ≤ (n:ℝ) * b := by
  have ht : (∑ i : Fin n, if k = i then z k else 0) = z k := by simp
  conv_lhs => arg 1; rhs; rw [← ht]
  rw [← Finset.sum_sub_distrib]
  apply total_bound
  intro i
  by_cases he : i = k
  · subst i
    simpa using hb
  rw [if_neg (Ne.symm he),sub_zero]
  exact h i he

lemma double (k a : Fin n) (ha : k ≠ a) (hb : 0 ≤ b)
    (h : ∀ i, i ≠ k → i ≠ a → |z i| ≤ b) :
    |(∑ i, z i) - (z k + z a)| ≤ (n:ℝ) * b := by
  let r := fun i ↦ z i - if k = i then z k else 0
  have hr : |(∑ i, r i) - r a| ≤ (n:ℝ) * b := by
    apply single a hb
    intro i hi
    by_cases he : i = k
    · subst i
      simpa [r] using hb
    simpa [r,Ne.symm he] using h i he hi
  simpa [r,Finset.sum_sub_distrib,ha,sub_add_eq_sub_sub] using hr

lemma triple {x y z M r : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ r) (hz : |z| ≤ M) :
    |x * y * z| ≤ M * r * M := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)) hz
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hy))
end Sums

lemma Lower.neg_simple (H : Lower U) {k h : Fin n} (hk : k.val+1 = h.val) :
    U.inv h k = -U.val h k := by
  have hne : h ≠ k := by omega
  rw [← H.row,H.simple k h hk,Matrix.one_apply_ne hne,zero_sub]

end Peel

section Remainders

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {K T : Frame n} {s : Fin n → ℝ} {k h : Fin n}

variable {M r e : ℝ}

namespace Join
variable (H : Join U K T s)
include H

lemma pivot (hk : k.val + 1 = h.val) :
    U.val h k = K.val h k + s h / s k * T.val h k := by
  have a : k ≠ h := by omega
  rw [H.forward_entry]
  have ht := double (z := fun i ↦ K.val h i * (s i / s k) * T.val i k) k h a
    (le_refl (0:ℝ)) (by
      intro i hi hi'
      dsimp only
      by_cases hj : i < k
      · rw [H.tail.left _ _ hj,mul_zero,abs_zero]
      rw [H.word.left h i (by omega),zero_mul,zero_mul,abs_zero])
  dsimp only at ht
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero,H.word.unit,H.tail.unit,div_self (H.nz k),
    mul_one,mul_one,one_mul] at ht
  exact ht

lemma forward_error (hk : k.val + 1 = h.val) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hK : Bound K.val M) (hT : Bound T.val M)
    (hs : ∀ a, h < a → |s a / s k| ≤ e) (i : Fin n) :
    |U.val i k - (K.val i k + K.val i h * (s h / s k) * T.val h k)| ≤
      (n:ℝ) * (M * e * M) := by
  have a : k ≠ h := by omega
  have h0 := mul_nonneg (mul_nonneg hM he) hM
  have ht := double (z := fun j ↦ K.val i j * (s j / s k) * T.val j k) k h a h0 (by
    intro j hj hj'
    dsimp only
    by_cases hlt : j < k
    · rw [H.tail.left _ _ hlt,mul_zero,abs_zero]
      exact h0
    exact triple (hK i j) (hs j (by omega)) (hT j k))
  dsimp only at ht
  rw [H.tail.unit,div_self (H.nz k),mul_one,mul_one] at ht
  rw [H.forward_entry]
  exact ht

lemma inverse_error (hk : k.val + 1 = h.val) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hK : Bound K.inv M) (hT : Bound T.inv M)
    (hs : ∀ a, a < k → |s h / s a| ≤ e) (j : Fin n) :
    |-U.inv h j - (-K.inv h j + K.inv k j * (s h / s k) * T.val h k)| ≤
      (n:ℝ) * (M * e * M) := by
  have a : h ≠ k := by omega
  have h0 := mul_nonneg (mul_nonneg hM he) hM
  have ht := double (z := fun i ↦ T.inv h i * (s h / s i) * K.inv i j) h k a h0 (by
    intro i hi hi'
    dsimp only
    by_cases hlt : h < i
    · rw [H.tail.right _ _ hlt,zero_mul,zero_mul,abs_zero]
      exact h0
    exact triple (hT h i) (hs i (by omega)) (hK i j))
  dsimp only at ht
  rw [H.tail.counit,div_self (H.nz h),one_mul,one_mul,H.tail.neg_simple hk] at ht
  rw [← H.backward_entry] at ht
  rw [← abs_neg]
  convert ht using 2
  ring

end Join

end Remainders

section Approach

open LocalTest.Masked.Atlas LocalTest.Masked.Typical Matrix
variable {n : ℕ} {U : Frame n}

variable {K T : Frame n} {s : Fin n → ℝ} {k h : Fin n}

variable {M r e : ℝ}

namespace Join
variable (H : Join U K T s)
include H

lemma column_error (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hK : Bound K.val M) (hT : Bound T.val M)
    (hs : ∀ i j, j < i → |s i / s j| ≤ r) (i j : Fin n) :
    |U.val i j - K.val i j| ≤ (n:ℝ) * (M * r * M) := by
  have hp := mul_nonneg (mul_nonneg hM hr) hM
  have ht := single (z := fun a ↦ K.val i a * (s a / s j) * T.val a j) j hp (by
    intro a ha
    dsimp only
    rcases lt_or_gt_of_ne ha with ha|ha
    · rw [H.tail.left _ _ ha,mul_zero,abs_zero]
      exact hp
    exact triple (hK i a) (hs a j ha) (hT a j))
  dsimp only at ht
  rw [H.tail.unit,div_self (H.nz j),mul_one,mul_one] at ht
  rw [H.forward_entry]
  exact ht

lemma row_error (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hK : Bound K.inv M) (hT : Bound T.inv M)
    (hs : ∀ i j, j < i → |s i / s j| ≤ r) (i j : Fin n) :
    |U.inv i j - K.inv i j| ≤ (n:ℝ) * (M * r * M) := by
  have hp := mul_nonneg (mul_nonneg hM hr) hM
  have ht := single (z := fun a ↦ T.inv i a * (s i / s a) * K.inv a j) i hp (by
    intro a ha
    dsimp only
    rcases lt_or_gt_of_ne ha with ha|ha
    · exact triple (hT i a) (hs i a ha) (hK a j)
    rw [H.tail.right _ _ ha,zero_mul,zero_mul,abs_zero]
    exact hp)
  dsimp only at ht
  rw [H.tail.counit,div_self (H.nz i),one_mul,one_mul] at ht
  rw [H.backward_entry]
  exact ht
end Join

end Approach

end LocalTest.Masked.CutRecovery
end
