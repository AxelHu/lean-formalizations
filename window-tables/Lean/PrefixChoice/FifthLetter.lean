module
public import PrefixChoice.Screen

/-!
# The fifth letter at one common time
-/

@[expose] public section
namespace PrefixChoice.Window
open Finset
open scoped Classical

variable {α X : Type} {n l j r K : ℕ} {H : α → X → Prop} {T : Finset (ℕ → α)}

variable {Y : Type} {S A B : Finset Y} {f : ℕ → Y → α} {s : ℕ} {e : α}

/-- The rows agree up to, but not necessarily at, the indicated split.
The lower bound on the number of final colours is a conclusion. -/
structure PairAt (S : Finset Y) (f : ℕ → Y → α) (s : ℕ) (A : Finset Y) : Prop where
  sub : A ⊆ S
  two : #A = 2
  earlier : ∀ i < s, #(A.image (f i)) ≤ 1

noncomputable def countAt (S : Finset Y) (g : Y → α) (e : α) :=
  #(S.filter fun x => g x = e)

theorem Screen.fifth [Fintype α] [DecidableEq Y] (hs : Screen H S f 5 n)
    (hm : Mesh H 4) (ha : PairAt S f n A) (hb : PairAt S f s B) (hd : Disjoint A B)
    (he : Fintype.card α ^ (n-s) + 4 < countAt S (f n) e) :
    ¬ Visible H (insert e (A.image (f n) ∪ B.image (f n))) := by
  intro h
  have hab : #(A ∪ B) = 4 := by rw [card_union_of_disjoint hd,ha.two,hb.two]
  unfold countAt at he
  rw [← hab] at he
  obtain ⟨U,hu,ht,hd',hl,hg⟩ := heavy_suffix he
  have he' := hs ((A ∪ B) ∪ U) (union_subset (union_subset ha.sub hb.sub) hu) (by
    intro i hi
    by_cases hien : i = n
    · subst i
      apply h.mono
      rw [image_union,image_union]
      apply union_subset (subset_insert _ _)
      intro u hu'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu'
      rw [hl x hx]
      exact mem_insert_self _ _
    · have ht' : i < n := lt_of_le_of_ne hi hien
      apply hm
      rw [image_union,image_union]
      refine (card_union_le _ _).trans
        ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
      have hA := ha.earlier i ht'
      by_cases his : i < s
      · have hB := hb.earlier i his
        have hU : #(U.image (f i)) ≤ 2 := card_image_le.trans ht.le
        omega
      · have hB : #(B.image (f i)) ≤ 2 := card_image_le.trans hb.two.le
        have hU := hg i (Nat.le_of_not_lt his) ht'
        omega)
  rw [card_union_of_disjoint hd',hab,ht] at he'
  omega

/-- For a heavy outsider all four displayed letters must be distinct. -/
theorem five_distinct {a b : Finset α} (hm : Mesh H 4)
    (ha : #a ≤ 2) (hb : #b ≤ 2) (h : ¬Visible H (insert e (a ∪ b))) :
    #a = 2 ∧ #b = 2 ∧ Disjoint a b ∧ e ∉ a ∪ b := by
  have he : 4 < #(insert e (a ∪ b)) := lt_of_not_ge fun hu => h (hm _ hu)
  have h1 := card_insert_le e (a ∪ b)
  have h2 := card_union_le a b
  refine ⟨by omega,by omega,card_union_eq_card_add_card.mp (by omega),?_⟩
  intro hh
  rw [insert_eq_of_mem hh] at he
  omega

end PrefixChoice.Window
