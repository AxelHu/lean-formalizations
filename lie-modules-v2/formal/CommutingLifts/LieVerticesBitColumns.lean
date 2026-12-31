module
public import CommutingLifts.LieVerticesPolytabloidGram

/-!
# An outer product in one integer multiplication
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

/-- The low bit of each of the first n rows of width d. -/
def stripe (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (stripe d n <<< d) ||| 1

theorem split_column (d n a : ℕ) (hd : 0 < d) :
    (a &&& stripe d (n+1)) =
      (((a >>> d) &&& stripe d n) <<< d) + (a.testBit 0).toNat := by
  have h : (a.testBit 0).toNat < 2^d := by
    have : 1 < 2 ^ d := one_lt_pow₀ (by decide) hd.ne'
    cases a.testBit 0 <;> simp [this]
  rw [Nat.shiftLeft_add_eq_or_of_lt h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [stripe, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_bool_toNat]
  by_cases h0 : i = 0
  · simp [h0, Nat.not_le.mpr hd]
  · have ho : (1 : ℕ).testBit i = false := Bool.eq_false_iff.mpr fun e =>
      h0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp e)
    by_cases hi : d ≤ i
    · simp [ho, h0, hi, Nat.add_sub_of_le hi]
    · simp [ho, h0, hi]

theorem product_bit {d n i j : ℕ} (hi : i < n) (hj : j < d) (a b : ℕ) (hb : b < 2 ^ d) :
    ((a &&& stripe d n) * b).testBit (i*d+j) = (a.testBit (i*d) && b.testBit j) := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [split_column d n a (by omega), Nat.add_mul, Nat.shiftLeft_eq, mul_right_comm _ (2^d),
        Nat.zero_mul, Nat.zero_add, ← show ∀ x : ℕ, (x % 2^d).testBit j = x.testBit j from fun x => by simp [hj]]
      cases e : a.testBit 0 <;> simp [Nat.mod_eq_of_lt hb]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hb' : (a.testBit 0).toNat * b < 2 ^ d := by
        cases a.testBit 0 <;> simp [hb]
      rw [split_column d n a (by omega), Nat.add_mul, Nat.shiftLeft_eq, mul_right_comm _ (2^d),
        Nat.add_comm (_ * 2^d), Nat.succ_mul, add_right_comm, Nat.testBit_add _ _ d,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hb', zero_add,
        ih (by omega), Nat.testBit_shiftRight, add_comm d (i*d)]

def outer (d k a b : ℕ) : ℕ :=
  ((a >>> k) &&& stripe d d) * ((b >>> (k*d)) % (1 <<< d))

theorem outer_bit {d : ℕ} (i j : Fin d) (k a b : ℕ) :
    (outer d k a b).testBit (i.val*d+j.val) =
      (a.testBit (i.val*d+k) && b.testBit (k*d+j.val)) := by
  unfold outer
  rw [Nat.shiftLeft_eq, one_mul, product_bit i.isLt j.isLt _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp [Nat.testBit_shiftRight, add_comm k (i.val*d), j.isLt]

end Packed

end LieVertices

end
end CommutingLifts
