import FromLeft

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

variable {w w' : ℕ → ℕ → R} {n u N M : ℕ}

/-- Values beyond the left edge never affect a completed scan. -/
def agree (w w' : ℕ → ℕ → R) (n : ℕ) :=
  ∀ i < n, ∀ b ≤ i+1, w i b = w' i b

theorem agree_product (h : agree w w' n) {j : ℕ} (hj : u+j ≤ n) :
    product w u j = product w' u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [product, product, h _ (by omega) _ (by omega), ih (by omega)]

theorem agree_piece (h : agree w w' n) (hN : n ≤ N) (hM : n ≤ M)
    (k : ℕ) (hk : k < n) : piece w N 0 k = piece w' M 0 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have eq := agree_product h (show 0+(k+1) ≤ n by omega)
    rw [from_left w N _ _ (by omega), from_left w' M _ _ (by omega),
      sum_range_succ, sum_range_succ, Nat.sub_self, product, product, mul_one, mul_one] at eq
    have same : (∑ i ∈ range k, piece w N 0 i * product w (0+(i+1)) (k-i)) =
        ∑ i ∈ range k, piece w' M 0 i * product w' (0+(i+1)) (k-i) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [ih i hi (by omega), agree_product h (by omega)]
    rw [same] at eq
    exact add_left_cancel eq

end Scan

end FlagRecovery.Pressure
