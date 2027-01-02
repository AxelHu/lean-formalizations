module
public import PrefixChoice.TradeLanguages
public import Mathlib.Tactic.Ring

/-!
# An explicit eliminator for unknown posterior sizes
-/

@[expose] public noncomputable section
namespace PrefixChoice.Trade
open Finset
open scoped Classical


namespace Route

variable {U : Type}

variable {m : ℕ}

/-- A row of length m has an unnormalised product with the first j
positions charged. The full product vanishes for any size in [1,m]. -/
def charge (j i : ℕ) (k : ℚ) : ℚ :=
  if i < j then k - (i+1 : ℕ) else k

def leftover (m j : ℕ) (k : ℚ) :=
  ∏ i : Fin m, charge j i.val k

def other (m j : ℕ) (k : ℚ) :=
  ∏ i : Fin m, if i.val = j then (1 : ℚ) else charge j i.val k

theorem peel (k : ℚ) (a : Fin m) (j : ℕ) (h : j = a.val ∨ j = a.val + 1) :
    leftover m j k = charge j a.val k * other m a.val k := by
  have he (i : Fin m) (hi : i ≠ a) : charge j i.val k = charge a.val i.val k := by
    unfold charge
    split_ifs <;> first | rfl | omega
  unfold other leftover
  rw [← mul_prod_erase univ (fun i : Fin m => charge j i.val k) (mem_univ a)]
  conv_rhs =>
    rhs
    rw [← mul_prod_erase _ _ (mem_univ a),ite_eq_left rfl,one_mul]
  apply congrArg (charge j a.val k * ·)
  exact prod_congr rfl fun i hi => (he i (mem_erase.mp hi).1).trans
    (ite_eq_right (mt Fin.ext (mem_erase.mp hi).1)).symm

theorem adjacent (k : ℚ) {j : ℕ} (hj : j < m) :
    k * (leftover m j k - leftover m (j+1) k) =
      ((j+1 : ℕ) : ℚ) * leftover m j k := by
  let a : Fin m := ⟨j,hj⟩
  rw [peel k a j (Or.inl rfl),peel k a (j+1) (Or.inr rfl)]
  simp only [charge,a,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true]
  ring

theorem vanish {k : ℕ} (hk : 1 ≤ k) (hl : k ≤ m) : leftover m m k = 0 := by
  let i : Fin m := ⟨k-1,by omega⟩
  apply prod_eq_zero (mem_univ i)
  rw [charge,ite_eq_left i.isLt,show i.val+1=k by dsimp [i]; omega,sub_self]

theorem telescope {k : ℕ} (hk : 1 ≤ k) (hl : k ≤ m) :
    (∑ j ∈ range m, ((j+1 : ℕ) : ℚ) * leftover m j k) = (k : ℚ) * k^m := by
  have ht (n : ℕ) (hn : n ≤ m) :
      (∑ j ∈ range n, ((j+1 : ℕ) : ℚ) * leftover m j k) =
        (k : ℚ) * (leftover m 0 k - leftover m n k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (by omega),← adjacent _ (show n < m by omega)]
      ring
  rw [ht m le_rfl,vanish hk hl]
  simp [leftover,charge]

end Route

end PrefixChoice.Trade
