module
public import CantorModuli.Generation

/-!
# One realizing allocation for every depth

All rows and all time horizons use the same token counts. The argument
telescopes products of cardinalities, without assuming division in
the coefficient field.
-/

@[expose] public section
namespace CantorModuli.Tree
open scoped Classical
open Finset

variable {S T : Forest} {p q : ℕ → ℕ} {i n : ℕ} {ds : List Rule}

noncomputable def allocation (T : Forest) (p : ℕ → ℕ) (hp : ∀ i, 0 < p i)
    {q : ℕ → ℕ} (r : Regular T q) (x : ℕ) : T.Charges
  | 0 => fun _ => x
  | j+1 => r.divide ⟨p j,q j,hp j,r.pos j⟩ (allocation T p hp r x j)

theorem allocation_step (hp : ∀ i, 0 < p i) (r : Regular T q) (x : ℕ)
    {d : Rule} (ha : d.src = p i) (hb : d.dst = q i) :
    allocation T p hp r x (i+1) = r.divide d (allocation T p hp r x i) := by
  have he : d = ⟨p i,q i,hp i,r.pos i⟩ := by cases d; simp_all
  rw [allocation,he]

theorem allocation_budget (hp : ∀ i, 0 < p i) (r : Regular T q) (x n : ℕ) :
    T.Budget p n (allocation T p hp r x) := by
  intro j _ v
  rw [allocation]
  exact (r.divide_tokens ⟨p j,q j,hp j,r.pos j⟩ rfl (allocation T p hp r x j) v).le

theorem occupied_eq (a : T.Charges) (n : ℕ) :
    ∑ v, occupied (a n v) = ((Forest.served a n).card:ℚ) := by
  rw [Forest.served,← sum_boole]
  apply sum_congr rfl
  intro v _
  simp only [occupied, Nat.pos_iff_ne_zero,ite_not]

theorem Table.bound (h : Table p q i n ds) (r : Regular T q)
    {a : T.Charges} (ha : T.Budget p n a) :
    (Fintype.card (T.vertex i):ℚ) * (Forest.served a n).card ≤
      (Fintype.card (T.vertex n):ℚ) * ∑ u, best occupied ds (a i u) := by
  induction h with
  | done => simp [best,occupied_eq]
  | @step j k d t h₁ h₂ htail ih =>
    have hi := ih ha
    have hj := r.level_upper ha htail.order h₁ h₂ t
    rw [r.count,Nat.cast_mul] at hi
    have hq : 0 < (q j:ℚ) := by exact_mod_cast r.pos j
    apply le_of_mul_le_mul_left _ hq
    calc
      _ = _ := by rw [mul_left_comm,← mul_assoc]
      _ ≤ _ := hi
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := mul_left_comm _ _ _

theorem Table.attained (h : Table p q i n ds) (hp : ∀ i, 0 < p i)
    (r : Regular T q) (x : ℕ) :
    (Fintype.card (T.vertex i):ℚ) * (Forest.served (allocation T p hp r x) n).card =
      (Fintype.card (T.vertex n):ℚ) * ∑ u, best occupied ds (allocation T p hp r x i u) := by
  induction h with
  | done => rw [best,occupied_eq]
  | @step j k d t h₁ h₂ htail ih =>
    rw [r.count,Nat.cast_mul] at ih
    nth_rw 1 [allocation_step hp r x h₁ h₂] at ih
    rw [r.divide_value d h₂] at ih
    have hq : 0 < (q j:ℚ) := by exact_mod_cast r.pos j
    apply mul_left_cancel₀ hq.ne'
    rw [mul_left_comm,← mul_assoc,ih,mul_left_comm]

end CantorModuli.Tree
