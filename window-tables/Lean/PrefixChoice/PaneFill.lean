module
public import PrefixChoice.PaneDistinct

/-!
# Realizing the truncated capacity sequence by integer slots
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {v : ℕ}

def storey (p v n i : ℕ) :=
  min n (capacity p (v-i+1)) - min n (capacity p (v-i))

def fill (p v n : ℕ) : Finset Slot :=
  ((range (v+1)) ×ˢ (range n)).filter fun b => 0 < b.1 ∧ b.2 < storey p v n b.1

theorem mem_fill {x : Slot} :
    x ∈ fill p v n ↔ 0 < x.1 ∧ x.1 ≤ v ∧ x.2 < storey p v n x.1 := by
  simp only [fill,mem_filter,mem_product,mem_range]
  unfold storey
  omega

theorem fill_count (hi : 0 < i) (hu : i ≤ v) :
    #(here (fill p v n) i) = storey p v n i := by
  have he : here (fill p v n) i = ({i} : Finset ℕ) ×ˢ (range (storey p v n i)) := by
    ext x
    simp only [here,mem_filter,mem_fill,mem_product,mem_range,mem_singleton]
    grind
  rw [he,card_product,card_singleton,card_range,one_mul]

theorem old_step (J : Finset Slot) (i : ℕ) :
    #(old J i) = #(old J (i+1)) + #(here J (i+1)) := by
  have he : old J i = old J (i+1) ∪ here J (i+1) := by
    ext x
    simp only [old,here,mem_filter,mem_union]
    grind
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (mem_filter.mp hx).2.ne (mem_filter.mp hy).2

theorem fill_bill (hp : 3 ≤ p) (v n i : ℕ) :
    #(old (fill p v n) i) = min n (capacity p (v-i)) := by
  suffices h : ∀ k a, v-a = k → #(old (fill p v n) a) = min n (capacity p k) from
    h (v-i) i rfl
  intro k
  induction k with
  | zero =>
    intro a he
    have hh : old (fill p v n) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have := (mem_fill.mp h1).2.1
      omega
    rw [hh,card_empty,capacity_zero,Nat.min_zero]
  | succ k ih =>
    intro a he
    have ha : v-(a+1) = k := by omega
    rw [old_step,ih (a+1) ha,fill_count (Nat.zero_lt_succ a) (by omega),storey,ha]
    have : capacity p k ≤ capacity p (k+1) := capacity_mono hp (Nat.le_succ k)
    change _ = min n (capacity p (k+1))
    omega

theorem fill_total (hp : 3 ≤ p) (hu : n ≤ capacity p v) :
    #(fill p v n) = n := by
  have he : old (fill p v n) 0 = fill p v n :=
    filter_true_of_mem (fun _ hx => (mem_fill.mp hx).1)
  have hn := fill_bill hp v n 0
  rwa [he,Nat.sub_zero,min_eq_left hu] at hn

theorem fill_pays (t : Chart α w) (e : Token) (hp : 3 ≤ p)
    (hu : n ≤ capacity p v) (hmin : capacity p (v-1) < n) (hi : 0 < i) :
    fee t e (fill p v n) i ≤ n+1+p := by
  have hprice := price_occupied (t.ink i) e (fill p v n) i
  have hcount := occupied_le (J := fill p v n) (h := v)
    (fun _ hx => (mem_fill.mp hx).2.1) i
  have he : #((seen e (fill p v n) i).image (t.ink i)) + #(here (fill p v n) i) ≤
      p + #(old (fill p v n) i) := by
    by_cases hl : i ≤ v
    · rw [fill_count hi hl,storey,fill_bill hp]
      have := capacity_step hp (v-i)
      have := capacity_min p (v-i)
      have hs : capacity p (v-i) ≤ capacity p (v-1) := capacity_mono hp (by omega)
      omega
    have hz : here (fill p v n) i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have := (mem_fill.mp h1).2.1
      omega
    rw [hz,card_empty]
    omega
  have h0 := (fee_iff _ _ _ _ _).mpr he
  rwa [fill_total hp hu] at h0

end PrefixChoice.Window.Game
