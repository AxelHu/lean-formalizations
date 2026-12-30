import RenewalEquation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fin.Tuple.Basic

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

/-- All choices in scan order, starting at the rightmost letter. -/
abbrev Paths (N n : ℕ) := Fin n → Fin (N + 1)

variable {N n : ℕ}

def digit (q : Paths N n) (i : ℕ) : ℕ :=
  if hi : i < n then (q ⟨i, hi⟩).val else 0

def push (d : Fin (N + 1)) (q : Paths N n) : Paths N (n + 1) :=
  Fin.cons d q

@[simp] theorem push_head (d : Fin (N + 1)) (q : Paths N n) :
    digit (push d q) 0 = d.val := by
  simp [digit, push]

@[simp] theorem push_more (d : Fin (N + 1)) (q : Paths N n) (j : ℕ) :
    digit (push d q) (j + 1) = digit q j := by
  by_cases hj : j < n
  · simp only [digit, dif_pos hj, dif_pos (Nat.succ_lt_succ hj)]
    exact congrArg Fin.val (Fin.cons_succ (α := fun _ : Fin (n+1) => Fin (N+1))
        d q (⟨j,hj⟩ : Fin n))
  simp [digit, hj]

theorem push_sum {M : Type*} [AddCommMonoid M] (f : Paths N (n + 1) → M) :
    ∑ q, f q = ∑ d : Fin (N + 1), ∑ q : Paths N n, f (push d q) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin (N + 1))
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl

def depth (q : Paths N n) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => depth q b i + digit q i - 1

theorem depth_push (d : Fin (N + 1)) (q : Paths N n) (b i : ℕ) :
    depth (push d q) b (i + 1) = depth q (b + d.val - 1) i := by
  induction i with
  | zero => simp [depth]
  | succ i ih => rw [depth, ih, push_more, depth]

def raw (w : ℕ → ℕ → R) (l b : ℕ) (q : Paths N n) : R :=
  ∏ i ∈ range n, step w (l + (n - 1 - i)) (depth q b i) (digit q i)

def leaf (w : ℕ → ℕ → R) (l b : ℕ) (q : Paths N n) : R :=
  if depth q b n = 0 then raw w l b q else 0

variable (w : ℕ → ℕ → R) (l b : ℕ) (d : Fin (N + 1)) (q : Paths N n)

theorem raw_push :
    raw w l b (push d q) = step w (l + n) b d * raw w l (b + d.val - 1) q := by
  unfold raw
  rw [prod_range_succ', mul_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, depth_push, push_head, push_more]
  rw [show depth (push d q) b 0 = b by rfl]
  apply congrArg (step w (l + n) b d * ·)
  apply prod_congr rfl
  intro i _
  rw [show n - (i + 1) = n - 1 - i by omega]

theorem leaf_push :
    leaf w l b (push d q) = step w (l + n) b d * leaf w l (b + d.val - 1) q := by
  unfold leaf
  rw [depth_push, raw_push]
  split <;> simp

end Scan

end FlagRecovery.Pressure
