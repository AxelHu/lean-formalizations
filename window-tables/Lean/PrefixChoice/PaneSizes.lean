module
public import PrefixChoice.PaneDouble

/-!
# Choosing integral sizes and controlling the root
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {q g : ℕ}

/-- Square roots of the group sizes. -/
def scale (q g : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => q^(2*clock q g (i+1))

theorem scale_pos (hq : 2 ≤ q) (g i : ℕ) : 0 < scale q g i := by
  cases i with
  | zero => exact Nat.one_pos
  | succ i => exact Nat.pow_pos (by omega)

theorem scale_le (hq : 2 ≤ q) (g i : ℕ) : scale q g i ≤ q^(2*clock q g i) := by
  cases i with
  | zero => exact Nat.pow_pos (by omega)
  | succ i => exact le_rfl

theorem four_up (hq : 2 ≤ q) (hg : 1 ≤ g) (i : ℕ) :
    4*scale q g i ≤ scale q g (i+1) := by
  have hq' : 4 ≤ q^2 := Nat.pow_le_pow_left hq 2
  have hi : clock q g i < clock q g (i+1) := clock_strict hq hg (Nat.lt_succ_self i)
  apply (Nat.mul_le_mul hq' (scale_le hq g i)).trans
  rw [← pow_add,scale]
  exact Nat.pow_le_pow_right (by omega) (by omega)

def cylinderGrid (hq : 2 ≤ q) (hg : 1 ≤ g) : Grid where
  size i := scale q g i ^ 2
  one := by rw [scale,one_pow]
  inc := by
    apply strictMono_nat_of_lt_succ
    intro i
    have := four_up hq hg i
    have := scale_pos hq g i
    exact Nat.pow_lt_pow_left (a := scale q g i) (b := scale q g (i+1)) (by omega) (by decide)
  nested := by
    intro i j hij
    cases i with
    | zero => exact one_dvd _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply pow_dvd_pow_of_dvd
        exact Nat.pow_dvd_pow q (Nat.mul_le_mul_left _ ((clock_strict hq hg).monotone hij))

theorem root_size (hq : 2 ≤ q) (hg : 1 ≤ g) (h : ℕ) :
    clock q g (h+2) ≤ (cylinderGrid hq hg).size (h+1) := by
  have hg' : g ≤ clock q g (h+1) := by
    rw [clock]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hv : clock q g (h+1) ≤ scale q g (h+1) := by
    rw [scale]
    exact (Nat.lt_pow_self (show 1 < q from hq)).le.trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  change _ ≤ scale q g (h+1)^2
  rw [pow_two,clock]
  exact Nat.mul_le_mul_right _ (hg'.trans hv)

theorem scale_time (hq : 2 ≤ q) (g i : ℕ) :
    clock q g (i+1) ≤ g*q^2 * scale q g i := by
  cases i with
  | zero => rw [clock,clock,scale,mul_one,mul_one]
  | succ i =>
    rw [clock,scale]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

end PrefixChoice.Window.Game
