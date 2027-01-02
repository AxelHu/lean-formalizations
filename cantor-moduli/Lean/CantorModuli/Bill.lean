module
public import CantorModuli.Arbitrary

/-!
# Computing the integer monotone directly from the parent maps

Every target vertex up to the terminal level has a surviving child.
This condition will hold automatically for a pruned target.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

namespace Forest
variable (T : Forest) (p q : ℕ → ℕ)

/-- For positive demand, this formula is exactly the ceiling. -/
noncomputable def count : ℕ → ∀ i, T.vertex i → ℕ
  | 0, _, _ => 1
  | j+1, i, v =>
    (q i * (∑ w ∈ T.below v, count j (i+1) w) - 1) / p i + 1

noncomputable def bill (n : ℕ) : T.Charges := fun i => T.count p q (n-i) i

theorem bill_pos (n i : ℕ) (u : T.vertex i) : 0 < T.bill p q n i u := by
  unfold bill
  cases n-i with
  | zero => simp [count]
  | succ k => rw [count]; exact Nat.succ_pos _

theorem bill_step {i n : ℕ} (hi : i < n) (u : T.vertex i) :
    T.bill p q n i u =
      (q i * (∑ w ∈ T.below u, T.bill p q n (i+1) w) - 1) / p i + 1 := by
  unfold bill
  rw [show n-i = n-(i+1)+1 by omega,count]

def Live (n : ℕ) := ∀ i < n, ∀ u : T.vertex i, (T.below u).Nonempty

theorem bill_prices (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    {n : ℕ} (h : T.Live n) :
    T.Prices p q n (T.bill p q n) where
  pos i _ := T.bill_pos p q n i
  leaf v := by simp [bill,count]
  upper i hi u := by
    rw [T.bill_step p q hi u]
    let a := q i * ∑ w ∈ T.below u, T.bill p q n (i+1) w
    have ht : a-1 < p i * ((a-1) / p i + 1) :=
      (Nat.div_lt_iff_lt_mul (hp i)).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm _ _)
    exact (show a ≤ a-1+1 by omega).trans ht
  lower i hi u := by
    rw [T.bill_step p q hi u,Nat.add_sub_cancel]
    let a := q i * ∑ w ∈ T.below u, T.bill p q n (i+1) w
    have ha : 0 < a := Nat.mul_pos (hq i)
      (sum_pos (fun w _ => T.bill_pos p q n _ w) (h i hi u))
    exact (Nat.mul_div_le (a-1) (p i)).trans_lt (Nat.sub_lt ha Nat.one_pos)

noncomputable def quote (n : ℕ) := ∑ u, T.bill p q n 0 u

end Forest

theorem conversion_cost {n : ℕ} {S T : Forest} {p : ℕ → ℕ}
    (K : Type*) [Field K] (g : Regular S p) (h : T.Live n)
    (ht : Fintype.card (T.vertex 0) = 1) :
    (∃ (F : Maps S T K) (D : T.vertex n → S.vertex n → K), Converts n F D)
      ↔ T.quote p (fun _ => 1) n ≤ Fintype.card (S.vertex 0) :=
  linear_iff K g (T.bill_prices p _ g.pos (fun _ => Nat.one_pos) h) ht

end CantorModuli.Tree
