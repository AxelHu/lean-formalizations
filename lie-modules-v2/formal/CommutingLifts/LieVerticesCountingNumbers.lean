module
public import CommutingLifts.LieVerticesCountingRecurrence

/-!
# A numerical recurrence with its boundary conditions
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

def orderAt (p i : ℕ) := p ^ ((p^i - 1)/(p-1))

def primeCount (p : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | i+1, b+1 =>
    primeCount p i (b+1) ^ p +
      (p^(b+1) - 1) * orderAt p i ^ (p-1) * primeCount p i b

theorem sylow_prime_count (p i b : ℕ) [hp : Fact p.Prime]
    (P : Sylow p (Sn (p^i))) :
    actionCount p b P (Letter (p^i)) = primeCount p i b := by
  induction i generalizing b with
  | zero =>
    cases b with
    | zero => rw [action_zero,primeCount]
    | succ b => rw [action_one P (Nat.succ_pos b), primeCount]
  | succ i ih =>
    cases b with
    | zero => rw [action_zero,primeCount]
    | succ b =>
      obtain ⟨T⟩ := (inferInstance : Nonempty (Sylow p (Sn (p^i))))
      rw [sylow_wreath T P b,ih (b+1) T,ih b T,primeCount,orderAt,sylow_power_order]

theorem prime_initializer (p i : ℕ) : primeCount p i 0 = 1 := by
  cases i <;> rfl

end
end CommutingLifts.LieVertices.Counting
