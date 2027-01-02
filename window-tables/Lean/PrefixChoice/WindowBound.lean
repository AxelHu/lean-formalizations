module
public import PrefixChoice.CommonBox

/-!
# The finite multiscale recurrence
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {h : ℕ}

theorem card_words [Fintype α] (T : Finset (ℕ → α)) (n : ℕ) :
    #(nodes T n) ≤ Fintype.card α ^ n := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (nodes T n)

noncomputable def bad (H : α → X → Prop) (T : Finset (ℕ → α)) (n h l : ℕ) :=
  (nodes T n).filter fun x => ¬Capped H (tails T x) h l

def overhead (a r l : ℕ) := ∑ j ∈ range (l+1), a^j * (r-1)

/-- A failed subordinate list bound carries a witness consisting of both
a depth and a test at that exact depth. -/
theorem Mesh.exceptions [Fintype X] (hm : Mesh H r) (hc : Capped H T K (n+l))
    (hk : K < r*(h+1)) : #(bad H T n h l) ≤ overhead (Fintype.card X) r l := by
  let e (j : ℕ) := univ.biUnion fun c : Fin j → X => many H T n h c
  have hs : bad H T n h l ⊆ (range (l+1)).biUnion e := by
    intro x hx
    obtain ⟨hp,he⟩ := mem_filter.mp hx
    unfold Capped at he
    push Not at he
    obtain ⟨j,hj,c,hmany⟩ := he
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),mem_biUnion.mpr
      ⟨c,mem_univ c,mem_filter.mpr ⟨hp,hmany⟩⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun j hj => ?_))
  have ha : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  have hu (c : Fin j → X) : #(many H T n h c) ≤ r - 1 := by
    have := hm.common_bound hc ha hk c
    omega
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _c : Fin j → X, (r-1) := sum_le_sum fun c _ => hu c
    _ = _ := by simp

/-- A uniform bound on the size at depth n, over all trees satisfying
the list bound at *every* level through n. -/
def MaxBound (H : α → X → Prop) (K n N : ℕ) :=
  ∀ T : Finset (ℕ → α), Capped H T K n → #(nodes T n) ≤ N

theorem cap_step [Fintype α] [Fintype X] {M N : ℕ} (hm : Mesh H r)
    (hk : K < r*(h+1)) (hs : MaxBound H K n M) (ht : MaxBound H h l N) :
    MaxBound H K (n+l) (M*N + overhead (Fintype.card X) r l * Fintype.card α ^ l) := by
  intro T hc
  let b := bad H T n h l
  have hb : b ⊆ nodes T n := filter_subset _ _
  have hp := hs T (hc.shorten (by omega))
  rw [count_nodes,← sum_sdiff hb]
  apply Nat.add_le_add
  · have hv (x) (hx : x ∈ nodes T n \ b) : #(nodes (tails T x) l) ≤ N := by
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      exact ht _ (of_not_not fun he => hn (mem_filter.mpr ⟨hx',he⟩))
    calc
      _ ≤ ∑ _x ∈ nodes T n \ b, N := sum_le_sum hv
      _ = #(nodes T n \ b) * N := by simp
      _ ≤ M*N := Nat.mul_le_mul_right N ((card_le_card sdiff_subset).trans hp)
  · calc
      _ ≤ ∑ _x ∈ b, Fintype.card α ^ l := sum_le_sum fun _ _ => card_words _ _
      _ = #b * Fintype.card α ^ l := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (hm.exceptions hc hk)

theorem Mesh.first_tier [Fintype α] [Fintype X] (hm : Mesh H r)
    (hr : 2 ≤ r) (hk : K < r*2) (n : ℕ) :
    MaxBound H K n (1 + n * (overhead (Fintype.card X) r 1 * Fintype.card α)) := by
  induction n with
  | zero =>
    intro T _
    simpa using card_words T 0
  | succ n ih =>
    have ht : MaxBound H 1 1 1 := fun _ hc => hm.direct hc hr
    have he := cap_step (h := 1) hm hk ih ht
    simpa only [Nat.succ_mul,Nat.add_assoc,mul_one,pow_one] using he

theorem cap_repeat [Fintype α] [Fintype X] {M N : ℕ} (hm : Mesh H r)
    (hk : K < r*(h+1)) (hs : MaxBound H K n M) (ht : MaxBound H h l N) (hN : 1 ≤ N)
    (p : ℕ) :
    MaxBound H K (n+p*l)
      ((M+p*(overhead (Fintype.card X) r l * Fintype.card α ^ l)) * N^p) := by
  induction p with
  | zero => simpa using hs
  | succ p ih =>
    intro T hc
    rw [Nat.succ_mul,← Nat.add_assoc] at hc ⊢
    refine (cap_step hm hk ih ht T hc).trans ?_
    rw [Nat.succ_mul,← Nat.add_assoc,pow_succ,mul_assoc (_ + _) (N^p) N,
      add_mul (_ + _) _ (N^p*N)]
    apply Nat.add_le_add (Nat.le_refl _)
    apply Nat.le_mul_of_pos_right
    exact Nat.mul_pos (Nat.pow_pos hN) hN

end PrefixChoice.Window
