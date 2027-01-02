module
public import PrefixChoice.PaneSizes

/-!
# Summing the guard budget independently of the number of scales
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


theorem Grid.blocks_cost (G : Grid) (m i : ℕ) : G.blocks m i * G.size i ≤ 2*m := by
  unfold blocks
  split
  · next hh =>
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (m-1) (G.size i)
    omega
  rw [zero_mul]
  exact Nat.zero_le _

theorem Grid.blocks_cover (G : Grid) (hi : G.size i < m) :
    m ≤ G.blocks m i * G.size i := by
  rw [blocks,ite_eq_left hi,Nat.mul_comm]
  have := Nat.lt_mul_div_succ (m-1) (G.pos i)
  omega

theorem half_step {a b A B : ℕ} (hp : 0 < B) (hAB : 4*A ≤ B)
    (ha : m ≤ a*A^2) (hb : b*B^2 ≤ 2*m) : 2*(b*B) ≤ a*A := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = 2*(b*B^2) := by rw [pow_two,mul_assoc,mul_assoc]
    _ ≤ 4*(a*A^2) := by omega
    _ = a*A*(4*A) := by rw [pow_two,Nat.mul_left_comm 4,mul_assoc,Nat.mul_left_comm 4]
    _ ≤ a*A*B := Nat.mul_le_mul_left _ hAB

theorem half_sum (v : ℕ → ℕ) (he : ∀ i, 2*v (i+1) ≤ v i) (h : ℕ) :
    (∑ i ∈ range (h+1), v i) + v h ≤ 2*v 0 := by
  induction h with
  | zero => rw [sum_range_succ,sum_range_zero,zero_add,two_mul]
  | succ h ih =>
    rw [sum_range_succ]
    have := he h
    rw [two_mul] at this
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left this _).trans ih)

variable {q g c : ℕ}

theorem bill_scales (hq : 2 ≤ q) (hg : 1 ≤ g) (m h : ℕ) :
    (∑ i ∈ range (h+1), (cylinderGrid hq hg).blocks m i * clock q g (i+1)) ≤
      g*q^2*(2*m) := by
  let G := cylinderGrid hq hg
  let v i := G.blocks m i * scale q g i
  have hh (i) : 2*v (i+1) ≤ v i := by
    by_cases he : G.size (i+1) < m
    · have hi := (G.inc (Nat.lt_succ_self i)).trans he
      exact half_step (scale_pos hq _ _) (four_up hq hg i) (G.blocks_cover hi)
        (G.blocks_cost m (i+1))
    unfold v
    rw [Grid.blocks,ite_eq_right he,zero_mul,mul_zero]
    exact Nat.zero_le _
  have h0 : v 0 ≤ m := by
    show G.blocks m 0 * 1 ≤ m
    rw [Grid.blocks,G.one,mul_one,Nat.div_one]
    split <;> omega
  have hs := half_sum v hh h
  have hv : (∑ i ∈ range (h+1), v i) ≤ 2*m := by omega
  apply le_trans _ (Nat.mul_le_mul_left _ hv)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold v
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (scale_time hq _ _)

def credit (q c : ℕ) := 1 + 2*c*q^2

theorem round_cost (hq : 2 ≤ q) (hg : 1 ≤ g) (c m h : ℕ) :
    #((cylinderGrid hq hg).agenda (clock q g) c m h) ≤ credit q c * g * m := by
  refine ((cylinderGrid hq hg).agenda_size _ _ _ _).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left c (bill_scales hq hg m h)) m).trans ?_)
  unfold credit
  rw [add_mul,one_mul,add_mul]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ hg) (le_of_eq ?_)
  ac_rfl

end PrefixChoice.Window.Game
