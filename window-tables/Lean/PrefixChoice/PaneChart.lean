module
public import PrefixChoice.FiveLists

/-!
# A common table of outer colours at the cuts
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

/-- An outer shell and a choice of branch. -/
abbrev Token := ℕ × Bool

/-- Complete pairs at the same shell use different slots. -/
abbrev Slot := ℕ × ℕ

/-- The palette at test i has q^(w i) colours. The two final letters
of the new pair use shell zero. The outermost shell h+1 uses false. -/
structure Chart (α : Type) (w : ℕ → ℕ) where
  last : Token → α
  ink : ∀ i, Token → Fin (w i) → α

def old (J : Finset Slot) (i : ℕ) := J.filter fun b => i < b.1
def here (J : Finset Slot) (i : ℕ) := J.filter fun b => i = b.1
def inner (J : Finset Slot) (i : ℕ) := J.filter fun b => b.1 < i

def seen (e : Token) (J : Finset Slot) (i : ℕ) : Finset Token :=
  insert e (((old J i).image Prod.fst) ×ˢ (univ : Finset Bool))

noncomputable def finalLetters {α : Type} (g : Token → α) (e : Token) (J : Finset Slot) :=
  ({g (0,false),g (0,true)} : Finset α) ∪ (seen e J 0).image g

noncomputable def fee {α : Type} {w : ℕ → ℕ} (t : Chart α w)
    (e : Token) (J : Finset Slot) (i : ℕ) : ℕ :=
  #((seen e J i).image (t.ink i)) + 2 * #(here J i) + #(inner J i) + 1

/-- One outer symbol, d-1 old pairs, and the current twins. -/
structure Challenge {α X : Type} {w : ℕ → ℕ}
    (H : α → X → Prop) (t : Chart α w) (r d h : ℕ)
    (e : Token) (J : Finset Slot) : Prop where
  levels : e.1 ≤ h+1
  star : e.1 = h+1 → e.2 = false
  count : #J + 1 = d
  slots : ∀ b ∈ J, 0 < b.1 ∧ b.1 < e.1 ∧ b.2 < d
  cuts : ∀ i, 0 < i → i < e.1 → fee t e J i ≤ r
  last : Visible H (finalLetters t.last e J)

def Closed {α X : Type} {w : ℕ → ℕ}
    (H : α → X → Prop) (t : Chart α w) (r d h : ℕ) :=
  t.last (0,false) ≠ t.last (0,true) ∧
  ∀ e J, ¬ Challenge H t r d h e J

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

theorem outer_seen (e : Token) (J : Finset Slot) (i : ℕ) : e ∈ seen e J i :=
  mem_insert_self _ _

theorem old_seen {b : Slot} (hb : b ∈ J) (hi : i < b.1) (a : Bool) :
    (b.1,a) ∈ seen e J i :=
  mem_insert_of_mem (mem_product.mpr
    ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hb,hi⟩),mem_univ _⟩)

theorem mem_seen {x : Token} :
    x ∈ seen e J i ↔ x = e ∨ ∃ b ∈ J, i < b.1 ∧ b.1 = x.1 := by
  simp only [seen,old,mem_insert,mem_product,mem_univ,and_true,mem_image,mem_filter,and_assoc]

theorem count_parts (J : Finset Slot) (i : ℕ) :
    #(inner J i) + #(here J i) + #(old J i) = #J := by
  have ht : inner J i ∪ here J i = J.filter fun b => ¬i < b.1 := by
    ext b
    simp only [inner,here,mem_union,mem_filter]
    grind
  have hd : Disjoint (inner J i) (here J i) := by
    apply disjoint_left.mpr
    intro b hx hy
    exact (mem_filter.mp hx).2.ne ((mem_filter.mp hy).2.symm)
  rw [← card_union_of_disjoint hd,ht,Nat.add_comm]
  exact card_filter_add_card_filter_not (fun b : Slot => i < b.1)

theorem fee_iff (t : Chart α w) (e : Token) (J : Finset Slot) (p i : ℕ) :
    fee t e J i ≤ #J + 1 + p ↔
    #((seen e J i).image (t.ink i)) + #(here J i) ≤ p + #(old J i) := by
  have := count_parts J i
  unfold fee
  omega

end PrefixChoice.Window.Game
