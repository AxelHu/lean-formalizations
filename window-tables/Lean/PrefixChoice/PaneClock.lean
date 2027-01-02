module
public import PrefixChoice.PaneExtract

/-!
# Explicit scale choices and the twelve-times-r upper bound
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

def clock (q g : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => g * q ^ (2 * clock q g k)

variable {g q : ℕ}

theorem clock_strict (hq : 2 ≤ q) (hg : 1 ≤ g) : StrictMono (clock q g) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [clock]
  exact lt_of_lt_of_le (Nat.lt_pow_self (show 1 < q from hq))
    ((Nat.pow_le_pow_right (show 0 < q by omega) (by omega)).trans
      (Nat.le_mul_of_pos_left _ hg))

theorem scale_cap (hq : 2 ≤ q) (hg : 1 ≤ g) (i : ℕ) :
    i+1 ≤ q ^ (2*clock q g i) := by
  apply Nat.succ_le_of_lt
  refine lt_of_le_of_lt ((clock_strict hq hg).id_le i) ?_
  refine lt_of_lt_of_le (Nat.lt_pow_self (show 1 < q from hq)) ?_
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem price_clock (hq : 2 ≤ q) (hg : 1 ≤ g) (i m : ℕ) :
    allowance q m (clock q g) i ≤ (4*m)*q^(2*clock q g i) := by
  have hh := Nat.mul_le_mul_left m (scale_cap hq hg i)
  unfold allowance
  rw [Nat.mul_assoc 4,Nat.mul_comm (i+1) m]
  omega

theorem reserve_clock (hq : 2 ≤ q) (g i m : ℕ) :
    reserve q m (clock q g) i ≤ allowance q m (clock q g) i := by
  unfold reserve allowance
  have ht : q^(clock q g i) ≤ q^(2*clock q g i) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.mul_le_mul_left m ht
  omega

/-- No closed table for these lengths forces a low-density tree, without
assuming either a growth pattern or a choice of recent splitting times. -/
theorem density [Fintype α] (hq : Fintype.card α = q) (hq' : 2 ≤ q) (hg : 1 ≤ g)
    (hd : 2 ≤ d) (mesh : Mesh H (d+p)) (hlen : clock q g (h+1) ≤ n)
    (hn : ¬∃ t : Chart α (clock q g), Closed H t (d+p) d h)
    {T : Finset (ℕ → α)} (hc : Capped H T (d+p+d-1) n) :
    g * #(nodes T n) ≤ 12*(d+p)*n := by
  let B := (4*(d+p))*q^(2*clock q g h)
  have hinc := (clock_strict hq' hg).monotone
  have hb (k : ℕ) (hk : k ≤ h) : allowance (Fintype.card α) (d+p) (clock q g) k ≤ B := by
    rw [hq]
    exact (price_clock hq' hg k _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (hinc hk))))
  have hp (k : ℕ) (_hk : k < h) :
      g * allowance (Fintype.card α) (d+p) (clock q g) k ≤ 4*(d+p)*clock q g (k+1) := by
    rw [hq,clock,Nat.mul_left_comm (4*(d+p)) g]
    exact Nat.mul_le_mul_left g (price_clock hq' hg _ _)
  have h₀ : 1 ≤ B := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hr : reserve (Fintype.card α) (d+p) (clock q g) h ≤ B := by
    rw [hq]
    exact (reserve_clock hq' g _ _).trans (price_clock hq' hg _ _)
  refine (denied mesh hd rfl hinc (Nat.le_add_right _ _) (Nat.le_add_left _ _) h₀ hr
    (fun k hk => hb k hk.le) hp hn hc).trans ?_
  have hv : g*B ≤ 4*(d+p)*n := by
    unfold B
    rw [Nat.mul_left_comm g]
    exact Nat.mul_le_mul_left _ hlen
  rw [Nat.mul_add,Nat.mul_assoc 12,Nat.mul_assoc 4]
  rw [Nat.mul_assoc 4] at hv
  omega

end PrefixChoice.Window.Game
