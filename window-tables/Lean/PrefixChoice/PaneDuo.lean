module
public import PrefixChoice.PanePeak

/-!
# Two occupied shells in the critical case
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


noncomputable def duo (f : Token → α) (i : ℕ) := ({f (i,false),f (i,true)} : Finset α)

theorem mem_duo (f : Token → α) (i : ℕ) (b : Bool) : f (i,b) ∈ duo f i := by
  cases b <;> simp [duo]

theorem duo_le (f : Token → α) (i : ℕ) : #(duo f i) ≤ 2 := by
  exact (card_insert_le _ _).trans (by rw [card_singleton])

theorem duo_eq (f : Token → α) (i : ℕ) (he : f (i,false) ≠ f (i,true)) :
    #(duo f i) = 2 := card_pair he

theorem duo_seen [DecidableEq α] {a : ℕ} (e : Token) (f : Token → α) (hn : (here J a).Nonempty)
    (hi : i < a) : duo f a ⊆ (seen e J i).image f := by
  intro x hx
  simp only [duo,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact mem_image_of_mem f (seen_pair hn hi _)
  exact mem_image_of_mem f (seen_pair hn hi _)

theorem price_three (hn : (here J j).Nonempty) (hi : i < j)
    (ht : t.ink i (j,false) ≠ t.ink i (j,true)) (hs : t.ink i e ∉ duo (t.ink i) j) :
    3 ≤ #((seen e J i).image (t.ink i)) := by
  have he := card_le_card (insert_subset (mem_image_of_mem (t.ink i) (outer_seen e J i))
    (duo_seen e (t.ink i) hn hi))
  rwa [card_insert_of_notMem hs,duo_eq _ _ ht] at he

theorem price_four {a : ℕ} (e : Token) (ha : (here J a).Nonempty) (hj : (here J j).Nonempty)
    (hia : i < a) (hij : i < j)
    (hta : t.ink i (a,false) ≠ t.ink i (a,true))
    (htj : t.ink i (j,false) ≠ t.ink i (j,true))
    (hs : Disjoint (duo (t.ink i) a) (duo (t.ink i) j)) :
    4 ≤ #((seen e J i).image (t.ink i)) := by
  have he := card_le_card (union_subset (duo_seen e (t.ink i) ha hia)
    (duo_seen e (t.ink i) hj hij))
  rwa [card_union_of_disjoint hs,duo_eq _ _ hta,duo_eq _ _ htj] at he

theorem Challenge.second (hc : Challenge H t (d+2) d h e J) (hd : 3 ≤ d) :
    ∃ a b, Outer J a ∧ Outer (inner J a) b ∧ b < a ∧ (here J b).Nonempty ∧
    #(here J a) = 1 ∧ #(old J b) = 1 := by
  have hm := hc.count
  obtain ⟨a,ha⟩ := occupied_top (card_pos.mp (show 0 < #J by omega))
  have ht := hc.peak ha
  have hn := card_pos.mpr ha.1
  have h1 : #(here J a) = 1 := by omega
  have hm' := count_parts J a
  rw [ha.2,card_empty] at hm'
  obtain ⟨b,hb⟩ := occupied_top (card_pos.mp (show 0 < #(inner J a) by omega))
  obtain ⟨hl,he,hf⟩ := ha.next hb
  exact ⟨a,b,ha,hb,hl,he.symm ▸ hb.1,h1,by rwa [hf]⟩

/-- At cut i every shell j in the same block above i has its
own two labels and neither can be used further out. -/
def Sealed (t : Chart α w) (L h : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ i j, L ≤ i → i < j → j ≤ h → B i = B j →
    t.ink i (j,false) ≠ t.ink i (j,true) ∧
    ∀ e : Token, j < e.1 → e.1 ≤ h+1 → (e.1 = h+1 → e.2 = false) →
      t.ink i e ∉ duo (t.ink i) j

variable {L : ℕ} {B : ℕ → ℕ}

theorem Challenge.different (hc : Challenge H t (d+2) d h e J)
    (hs : Sealed t L h B) (hi : L ≤ i) (hj : i < j)
    (hb : (here J j).Nonempty) (hn : (here J i).Nonempty) (ho : #(old J i) = 1) :
    B i ≠ B j := by
  intro hsame
  obtain ⟨_,hl,hh⟩ := hc.limits hb
  obtain ⟨ht,hx⟩ := hs i j hi hj hh hsame
  have h3 := price_three hb hj ht (hx e hl hc.levels hc.star)
  have := hc.pay hn
  have := card_pos.mpr hn
  omega

theorem closed_seven (h0 : t.last (0,false) ≠ t.last (0,true))
    (hs : Sealed t 1 h B)
    (hbad : ∀ i j, 0 < i → i < j → j ≤ h → B i ≠ B j →
      ¬Visible H (duo t.last 0 ∪ (duo t.last i ∪ duo t.last j))) :
    Closed H t (3+2) 3 h := by
  refine ⟨h0,?_⟩
  intro e J hc
  obtain ⟨a,b,ha,_,hlt,hb,_,ho⟩ := hc.second le_rfl
  have hi := (hc.limits hb).1
  have hj := hc.limits ha.1
  have hn := hc.different hs hi hlt ha.1 hb ho
  apply hbad _ _ hi hlt hj.2.2 hn
  exact hc.last.mono (union_subset_union (Subset.refl _) (union_subset
    (duo_seen _ _ hb hi) (duo_seen _ _ ha.1 hj.1)))

end PrefixChoice.Window.Game
