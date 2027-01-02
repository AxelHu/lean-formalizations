module
public import TriplePrice.ChargeMargin
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Charged digits over a field of characteristic zero

For a variable on any sample space, the hypothesis is just its charge and
the integrality of the reciprocals of the small natural numbers. The
binomial expansion is proved pointwise on the actual digits.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}


def smallUnits (H : Level (I → K)) (p : ℕ) :=
  ∀ j : ℕ, 0 < j → j < p → H.ok (j : I → K)⁻¹ 0

variable (H : Level (I → K))

def digit (X : I → Fin p) : I → K := fun i => (X i).val
def bin (X : I → Fin p) (j : ℕ) : I → K := fun i => (X i).val.choose j

theorem bin_next (X : I → Fin p) (j : ℕ) :
    bin (K := K) X (j+1) = bin X j * (digit (K := K) X - (j : I → K)) * (↑(j+1) : I → K)⁻¹ := by
  funext i
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.inv_apply, Pi.natCast_apply, bin, digit]
  rw [← div_eq_mul_inv, eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j)]
  by_cases hj : j ≤ (X i).val
  · rw [← Nat.cast_sub hj, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
  · rw [Nat.choose_eq_zero_of_lt (show (X i).val < j+1 by omega),
      Nat.choose_eq_zero_of_lt (show (X i).val < j by omega)]
    simp

theorem bin_cost (hu : smallUnits H p) (X : I → Fin p)
    {u : ℝ} (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u)) (j : ℕ) (hj : j < p) :
    H.ok (bin X j) (-(j*u)) := by
  induction j with
  | zero =>
    have hh : bin (K := K) X 0 = 1 := by funext i; simp [bin]
    rw [hh]; simpa using H.one
  | succ j ih =>
    rw [bin_next]
    exact H.times (H.mul (ih (by omega)) (H.sub hx (H.mono (H.natural j) (by linarith))))
      (hu _ (by omega) hj) (by rw [Nat.cast_succ]; linarith)

def charPow (θ : I → K) (X : I → Fin p) : I → K := fun i => θ i ^ (X i).val

def bracket (θ : I → K) (X : I → Fin p) :=
  ∑ j ∈ range (p-1), (θ-1)^j * bin X (j+1)

omit [CharZero K] in
theorem digit_expansion (θ : I → K) (X : I → Fin p) :
    (θ-1)*bracket θ X = charPow θ X - 1 := by
  rw [bracket,mul_sum]
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,Pi.one_apply,bin,charPow,← pow_succ',
    ← mul_assoc]
  have he : θ i ^ (X i).val =
      ∑ j ∈ range ((X i).val+1), (θ i - 1)^j * ((X i).val.choose j : K) := by
    simpa using add_pow (θ i-1) 1 (X i).val
  rw [he,sum_range_succ']
  simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,add_sub_cancel_right]
  symm
  apply sum_subset (range_mono (by have := (X i).isLt; omega : (X i).val ≤ p-1))
  intro j _ hj
  simp only [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

end TriplePrice.Charged
