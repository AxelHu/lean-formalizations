module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Determinantal divisors from one filtered contraction

The condition is tested on the reduction of the unweighted middle
matrix. All ordered minors have the predicted divisibility and the
leading minor has a cofactor with nonzero image in the residue field.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Matrix Finset

variable {n k : ℕ} {A K : Type*} [CommRing A] [Field K]

def prefixValue (d : Fin n → ℕ) (h : k ≤ n) : ℕ := ∑ j : Fin k, d (Fin.castLE h j)

def weighted (p : A) (d : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => p ^ d i * M i j * p ^ d j

/-- The conditions determining all nonempty Smith prefix sums over
a DVR with uniformizer p and residue homomorphism f. -/
def SharpMinors (f : A →+* K) (p : A) (d : Fin n → ℕ)
    (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ (k : ℕ) (hk : k ≤ n), 0 < k →
    (∀ r c : Fin k → Fin n, StrictMono r → StrictMono c →
      p ^ (2 * prefixValue d hk) ∣ (M.submatrix r c).det) ∧
    ∃ u : A, f u ≠ 0 ∧
      (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det = p ^ (2 * prefixValue d hk) * u

theorem weighted_minor (p : A) (d : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) A)
    (r c : Fin k → Fin n) :
    ((weighted p d M).submatrix r c).det =
      p ^ ((∑ i, d (r i)) + ∑ j, d (c j)) * (M.submatrix r c).det := by
  have hm : (weighted p d M).submatrix r c =
      diagonal (fun i => p ^ d (r i)) * M.submatrix r c * diagonal (fun j => p ^ d (c j)) := by
    ext i j
    simp [weighted, mul_diagonal, diagonal_mul]
  rw [hm, det_mul, det_mul, det_diagonal, det_diagonal,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, pow_add]
  ac_rfl

theorem prefix_le_of_strictMono (d : Fin n → ℕ) (hd : Monotone d)
    (h : k ≤ n) {r : Fin k → Fin n} (hr : StrictMono r) :
    prefixValue d h ≤ ∑ i, d (r i) := by
  apply sum_le_sum
  intro i _
  apply hd
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt (ih (mem_univ _)) (hr Fin.castSucc_lt_succ)

theorem leading_certificate (f : A →+* K) (p : A) (d : Fin n → ℕ)
    (M : Matrix (Fin n) (Fin n) A) (hd : Monotone d)
    (h : ∀ (k : ℕ) (hk : k ≤ n), 0 < k →
      ((M.map f).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) :
    SharpMinors f p d (weighted p d M) := by
  intro k hk hpos
  constructor
  · intro r c hr hc
    rw [weighted_minor]
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    rw [two_mul]
    exact Nat.add_le_add (prefix_le_of_strictMono d hd hk hr) (prefix_le_of_strictMono d hd hk hc)
  · refine ⟨(M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det, ?_, ?_⟩
    · rw [f.map_det_submatrix]
      exact h k hk hpos
    · rw [weighted_minor, two_mul]
      rfl

end TriplePrice
