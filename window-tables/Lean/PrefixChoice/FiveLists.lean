module
public import PrefixChoice.PairPacking

/-!
# Finite all-prefix bounds with a choice of backward windows
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

/-- Exclude an ordered chain of d earlier pairs. The condition on the first
pair is written weakly because the distinctness follows from the mesh. -/
def NoLadder (H : α → X → Prop) (d : ℕ) :=
  ∀ a : Finset α, #a ≤ 2 → ∀ z, ¬Ladder H a {z} d

theorem noLadder_card [Fintype α] (hm : Mesh H 4)
    (hq : Fintype.card α < 3+2*(j+1)) : NoLadder H (j+1) :=
  fun _ ha _ hl => hq.not_ge (hl.alphabet hm ha)

variable [Fintype α] {d : ℕ} {p w : ℕ → ℕ}

/-- At a time when the population is large and increases, at least one
window has a small increment. The final threshold p(d) can be zero. -/
theorem Mesh.slow_window (hm : Mesh H 4) (hno : NoLadder H d)
    (hq : 1 ≤ Fintype.card α)
    (hw : ∀ i < d, Fintype.card α ^ w i + 4 ≤ p i)
    (hp : ∀ i < d, p (i+1) ≤ p i)
    (hs : Capped H T 5 (n+1))
    (hbig : Fintype.card α * p 0 < #(nodes T (n+1)))
    (hnew : #(nodes T n) < #(nodes T (n+1))) :
    ∃ i < d, #(nodes T (n+1)) ≤ #(nodes T (n+1-w i)) + 2*(Fintype.card α * p (i+1)+1) := by
  obtain ⟨A,ha⟩ := current_pair (n := n) (f := col n) (S := nodes T (n+1))
    (by rw [head_nodes T (Nat.le_succ _)]; exact hnew)
  have he : ∃ z, p 0 < countAt (nodes T (n+1)) (col n n) z := by
    by_contra! h
    have ht := count_light (nodes T (n+1)) (col n n) (p 0)
    rw [filter_true_of_mem (fun _ _ => h _)] at ht
    exact hbig.not_ge ht
  obtain ⟨z,hz⟩ := he
  have hE : ∀ e ∈ ({z} : Finset α), p 0 < countAt (nodes T (n+1)) (col n n) e := by
    simpa
  by_contra! hall
  apply hno _ (card_image_le.trans ha.two.le) z
  apply hs.screen.extract hm ha (singleton_nonempty _) hE _ hp
  intro i hi
  refine rich_of_growth (s := n+1-w i) ha ?_ ?_
  · exact (Nat.add_le_add_right (Nat.pow_le_pow_right hq (by omega)) _).trans (hw i hi)
  · rw [head_nodes T (Nat.sub_le _ _)]
    exact hall i hi

/-- A backward induction priced in units of a common denominator L. -/
theorem pay_windows {f : ℕ → ℕ} {B c L : ℕ} {a : ℕ → ℕ}
    (h0 : f 0 ≤ B) (hlen : ∀ i < d, 0 < w i)
    (ha : ∀ i < d, a i ≤ B)
    (hcost : ∀ i < d, L * a i ≤ c * w i)
    (hjump : ∀ j < n, B < f (j+1) → f j < f (j+1) →
      ∃ i < d, f (j+1) ≤ f (j+1-w i) + a i) :
    L * f n ≤ L * (B+B) + c*n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      exact (Nat.mul_le_mul_left _ (h0.trans (Nat.le_add_right _ _))).trans
        (Nat.le_add_right _ _)
    | succ n =>
      have prev (t) (ht : t < n+1) := ih t ht fun j hj => hjump j (by omega)
      by_cases hb : f (n+1) ≤ B
      · exact (Nat.mul_le_mul_left _ (hb.trans (Nat.le_add_right _ _))).trans
          (Nat.le_add_right _ _)
      by_cases hnew : f (n+1) ≤ f n
      · exact (Nat.mul_le_mul_left _ hnew).trans ((prev n (by omega)).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.le_succ _)) _))
      obtain ⟨i,hi,hp'⟩ := hjump n (by omega) (by omega) (by omega)
      have hw := hlen i hi
      by_cases hle : w i ≤ n+1
      · have hu := prev (n+1-w i) (by omega)
        apply le_trans (Nat.mul_le_mul_left L hp')
        rw [mul_add]
        refine (Nat.add_le_add hu (hcost i hi)).trans ?_
        rw [Nat.add_assoc,← mul_add,Nat.sub_add_cancel hle]
      · rw [Nat.sub_eq_zero_of_le (by omega)] at hp'
        have hh := hp'.trans (Nat.add_le_add h0 (ha i hi))
        exact (Nat.mul_le_mul_left L hh).trans (Nat.le_add_right _ _)

theorem Mesh.five_lists {L c : ℕ} (hm : Mesh H 4) (hno : NoLadder H d)
    (hq : 1 ≤ Fintype.card α) (hlen : ∀ i < d, 0 < w i)
    (hw : ∀ i < d, Fintype.card α ^ w i + 4 ≤ p i)
    (hp : ∀ i < d, p (i+1) ≤ p i)
    (hcost : ∀ i < d, L * (2*(Fintype.card α * p (i+1)+1)) ≤ c * w i)
    (hs : Capped H T 5 n) :
    L * #(nodes T n) ≤ L * (4*(Fintype.card α * p 0 + 1)) + c*n := by
  let B := 2*(Fintype.card α * p 0 + 1)
  have he : 4*(Fintype.card α * p 0 + 1) = B+B := by unfold B; omega
  rw [he]
  apply pay_windows (f := fun j => #(nodes T j)) _ hlen _ hcost
  · intro j hj hbig hnew
    exact hm.slow_window hno hq hw hp (hs.shorten hj) (by unfold B at hbig; omega) hnew
  · have := card_words T 0
    simp only [pow_zero] at this
    unfold B
    omega
  · intro i hi
    have hm' (k : ℕ) (hk : k ≤ d) : p k ≤ p 0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact (hp k hk).trans (ih (by omega))
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (hm' _ hi)) _)

end PrefixChoice.Window
