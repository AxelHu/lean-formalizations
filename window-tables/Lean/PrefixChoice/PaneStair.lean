module
public import PrefixChoice.PaneReady

/-!
# The stack of repeated pairs below the two outer pairs
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {a b L : ℕ}

def stack (L n : ℕ) :=
  (range n).image fun u => (L-u/2,u%2)

def stair (b j L n : ℕ) := insert (b,0) (insert (j,0) (stack L n))

theorem stack_card (hu : n ≤ 2*L) : #(stack L n) = n := by
  unfold stack
  rw [card_image_iff.mpr,card_range]
  intro x hx y hy he
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  simp only [Prod.mk.injEq] at he
  omega

theorem stack_mem {x : Slot} (hu : n ≤ 2*L) (hx : x ∈ stack L n) :
    0 < x.1 ∧ x.1 ≤ L ∧ x.2 < 2 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hv
  change 0 < L-v/2 ∧ L-v/2 ≤ L ∧ v%2 < 2
  omega

structure Flight (J : Finset Slot) (b j L : ℕ) : Prop where
  gap : L < j
  outer : j < b
  first : (b,0) ∈ J
  second : (j,0) ∈ J
  all : ∀ x ∈ J, x = (b,0) ∨ x = (j,0) ∨ 0 < x.1 ∧ x.1 ≤ L ∧ x.2 < 2
  repeated : ∀ i, 0 < i → i ≤ L → stack L (2*(L-i)) ⊆ old J i

theorem stair_flight (hl : L < j) (hj : j < b) (hn : 2*L ≤ n+1) (hu : n ≤ 2*L) :
    Flight (stair b j L n) b j L ∧ #(stair b j L n) = n+2 := by
  have hout (a) (ha : L < a) : (a,0) ∉ stack L n := fun hx =>
    ha.not_ge (stack_mem hu hx).2.1
  unfold stair
  refine ⟨⟨hl,hj,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),?_,?_⟩,?_⟩
  · intro x hx
    simp only [mem_insert] at hx
    exact hx.imp id (fun hv => hv.imp id (stack_mem hu))
  · intro i hi _ x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hv
    refine mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_range.mpr (show v < n by omega)))),?_⟩
    change i < L-v/2
    omega
  have hb : (b,0) ∉ insert (j,0) (stack L n) := by
    simp only [mem_insert,Prod.mk.injEq]
    exact not_or.mpr ⟨fun h => hj.ne h.1.symm,hout _ (hl.trans hj)⟩
  rw [card_insert_of_notMem hb,card_insert_of_notMem (hout _ hl),stack_card hu]

theorem Flight.level (hs : Flight J b j L) (x) (hx : x ∈ J) :
    0 < x.1 ∧ x.1 ≤ b := by
  have := hs.gap
  have := hs.outer
  rcases hs.all x hx with rfl|rfl|hz <;> (try dsimp only) <;> omega

theorem Flight.localBound (hs : Flight J b j L) : #(here J i) ≤ 2 := by
  have he : here J i ⊆ {(i,0),(i,1)} := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    have hh : x.2 < 2 := by
      rcases hs.all _ h1 with rfl|rfl|hy
      · exact Nat.zero_lt_succ _
      · exact Nat.zero_lt_succ _
      exact hy.2.2
    simp only [mem_insert,mem_singleton,Prod.ext_iff]
    omega
  exact (card_le_card he).trans (card_pair (by simp)).le

theorem Flight.cash (hs : Flight J b j L) (hi : 0 < i) (hl : i ≤ L) :
    2*(L-i)+2 ≤ #(old J i) := by
  have hu : 2*(L-i) ≤ 2*L := by omega
  let R := stack L (2*(L-i))
  have h1 := hl.trans_lt hs.gap
  have h2 := h1.trans hs.outer
  have he : insert (b,0) (insert (j,0) R) ⊆ old J i :=
    insert_subset (mem_filter.mpr ⟨hs.first,h2⟩)
      (insert_subset (mem_filter.mpr ⟨hs.second,h1⟩) (hs.repeated i hi hl))
  have hout (a) (ha : L < a) : (a,0) ∉ R := fun hx =>
    ha.not_ge (stack_mem hu hx).2.1
  have hb : (b,0) ∉ insert (j,0) R := by
    simp only [mem_insert,Prod.mk.injEq]
    exact not_or.mpr ⟨fun h => hs.outer.ne h.1.symm,hout _ (hs.gap.trans hs.outer)⟩
  have ht := card_le_card he
  rw [card_insert_of_notMem hb,card_insert_of_notMem (hout _ hs.gap)] at ht
  exact (congrArg (fun k => k+2) (stack_card hu)).symm.le.trans ht

end PrefixChoice.Window.Game
