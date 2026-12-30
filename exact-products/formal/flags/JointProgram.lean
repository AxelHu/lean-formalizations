import JointCosts

/-!
Weak duality for the simultaneous reading problem.
An allocation is recorded by the amounts paid, with unused
capacities left at the end. There is no integrality constraint.
-/

noncomputable section
namespace FlagRecovery.Joint

inductive Allocation : List Item → ℝ → ℝ → ℝ → Prop
  | nil {j b : ℝ} (hj : 0 ≤ j) (hb : 0 ≤ b) : Allocation [] j b 0
  | cons {l : List Item} {x : Item} {j b a s : ℝ}
      (nn : 0 ≤ a) (cap : a ≤ x.cost)
      (tail : Allocation l (j - a) (b - extra x a) s) :
      Allocation (x::l) j b (a/x.cost + s)

variable {l : List Item} {x : Item} {a j b s A B : ℝ}

theorem feasible (l : List Item) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    Allocation l j b (value l j b) := by
  induction l generalizing j b with
  | nil => exact Allocation.nil hj hb
  | cons x l ih =>
    obtain ⟨nn,cap,left,right⟩ := capacity x hj hb
    exact Allocation.cons nn cap (ih left right)

theorem value_nn (l : List Item) (hj : 0 ≤ j) (hb : 0 ≤ b) :
    0 ≤ value l j b := by
  induction l generalizing j b with
  | nil => exact le_rfl
  | cons x l ih =>
    obtain ⟨nn,_,left,right⟩ := capacity x hj hb
    exact add_nonneg (div_nonneg nn x.pos.le) (ih left right)

def price (x : Item) (A B : ℝ) := if x.flag then B else A

def remainder : List Item → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | x :: l, A, B => max (1-price x A B*x.cost) 0 + remainder l A B

def bill (l : List Item) (j b A B : ℝ) :=
  A*j + (B-A)*b + remainder l A B

theorem bill_step (x : Item) (l : List Item) (j b A B a : ℝ) :
    bill (x::l) j b A B = price x A B*a + max (1-price x A B*x.cost) 0 +
      bill l (j-a) (b-extra x a) A B := by
  simp only [bill,remainder,price,extra]
  cases x.flag <;> simp <;> ring

theorem linear_cap (p : ℝ) (ha : 0 ≤ a) (hc : a ≤ x.cost) :
    a/x.cost ≤ p*a + max (1-p*x.cost) 0 := by
  have lo : 0 ≤ a/x.cost := div_nonneg ha x.pos.le
  have hi : a/x.cost ≤ 1 := (div_le_one x.pos).mpr hc
  have t : a/x.cost * (1-p*x.cost) ≤ max (1-p*x.cost) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) lo).trans
      (mul_le_of_le_one_left (le_max_right _ _) hi)
  have eq : a/x.cost * (p*x.cost) = p*a := by
    rw [mul_comm p,← mul_assoc,div_mul_cancel₀ _ x.pos.ne',mul_comm]
  rw [mul_sub,mul_one,eq] at t
  linarith

theorem weak (primal : Allocation l j b s) (ap : 0 ≤ A) (ab : A ≤ B) :
    s ≤ bill l j b A B := by
  induction primal with
  | @nil j b hj hb =>
    rw [bill,remainder,add_zero]
    exact add_nonneg (mul_nonneg ap hj) (mul_nonneg (sub_nonneg.mpr ab) hb)
  | @cons l x j b a s nn cap _ ih =>
    rw [bill_step x l j b A B a]
    exact add_le_add (linear_cap _ nn cap) ih

theorem upper (l : List Item) (A : ℝ) {B B' : ℝ} (more : B ≤ B') :
    remainder l A B' ≤ remainder l A B := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have h : price x A B ≤ price x A B' := by
      unfold price
      cases x.flag <;> simp [more]
    rw [remainder,remainder]
    exact add_le_add (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h x.pos.le) 1)
      le_rfl) ih

theorem no_fee {v : ℝ} (pos : 0 < v) (small : ∀ x ∈ l, v ≤ x.cost) :
    remainder l (1/v) (1/v) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have m := mul_le_mul_of_nonneg_left (small x List.mem_cons_self) (one_div_nonneg.mpr pos.le)
    rw [one_div_mul_cancel pos.ne'] at m
    have h : price x (1/v) (1/v) = 1/v := by simp [price]
    rw [remainder,h,max_eq_right (sub_nonpos.mpr m),zero_add]
    exact ih fun y hy => small _ (List.mem_cons_of_mem x hy)

end FlagRecovery.Joint
