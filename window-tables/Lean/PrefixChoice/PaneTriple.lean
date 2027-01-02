module
public import PrefixChoice.PaneDuo

/-!
# Only two complete pairs fit in the exterior blocks
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {L : ℕ} {B : ℕ → ℕ}

/-- The blocks that feed the interior tests. Different blocks
are distinguished even when an inner test no longer reads their indices. -/
structure Exterior (t : Chart α w) (L h : ℕ) (B : ℕ → ℕ) : Prop where
  sealedAt : Sealed t L h B
  split : ∀ i a, L ≤ i → i < a → a ≤ h → t.ink i (a,false) ≠ t.ink i (a,true)
  apart : ∀ i a b, L ≤ i → i < b → b < a → a ≤ h → B b ≠ B a →
    Disjoint (duo (t.ink i) a) (duo (t.ink i) b)

theorem after_two {a b c : ℕ} (ha : Outer J a) (hb : Outer (inner J a) b)
    (hc : Outer (inner J b) c) :
    c < b ∧ (here J c).Nonempty ∧ #(old J c) ≤ #(here J b) + #(here J a) := by
  obtain ⟨_,_,he⟩ := ha.next hb
  obtain ⟨v,hv⟩ := hc.1
  obtain ⟨h1,h2⟩ := mem_filter.mp hv
  obtain ⟨h3,h4⟩ := mem_filter.mp h1
  refine ⟨h2.symm ▸ h4,⟨v,mem_filter.mpr ⟨h3,h2⟩⟩,?_⟩
  rw [← he]
  apply le_trans _ (card_union_le (here J b) (old J b))
  apply card_le_card
  intro x hx
  obtain ⟨hh,hl⟩ := mem_filter.mp hx
  rcases lt_trichotomy x.1 b with lt | eq | gt
  · exact absurd (hc.bound _ (mem_filter.mpr ⟨hh,lt⟩)) hl.not_ge
  · exact mem_union_left _ (mem_filter.mpr ⟨hh,eq.symm⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hh,gt⟩)

theorem Challenge.high (hc : Challenge H t (d+2) d h e J)
    (hs : Exterior t L h B) (hd : 3 ≤ d) :
    #(J.filter fun x => L ≤ x.1) ≤ 2 := by
  obtain ⟨a,b,ha,hb,hlt,hb',hna,hnb⟩ := hc.second hd
  have hh := (hc.limits ha.1).2.2
  by_cases hL : L ≤ b
  · have hne := hc.different hs.sealedAt hL hlt ha.1 hb' hnb
    have h2 := cost_pair e ha.1 hlt (hs.split _ _ hL hlt hh)
    have hm := hc.pay hb'
    have hsub : (J.filter fun x => L ≤ x.1) ⊆ here J b ∪ old J b := by
      intro x hx
      obtain ⟨h1,h3⟩ := mem_filter.mp hx
      rcases lt_trichotomy x.1 b with lt | eq | gt
      · obtain ⟨c,hc'⟩ := occupied_top
          (show (inner J b).Nonempty from ⟨x,mem_filter.mpr ⟨h1,lt⟩⟩)
        have hLc := h3.trans (hc'.bound _ (mem_filter.mpr ⟨h1,lt⟩))
        obtain ⟨hcb,hp,hq⟩ := after_two ha hb hc'
        have h4 := price_four e ha.1 hb' (hcb.trans hlt) hcb
          (hs.split _ _ hLc (hcb.trans hlt) hh)
          (hs.split _ _ hLc hcb (hlt.le.trans hh))
          (hs.apart _ _ _ hLc hcb hlt hh hne)
        have := hc.pay hp
        have := card_pos.mpr hp
        exfalso
        omega
      · exact mem_union_left _ (mem_filter.mpr ⟨h1,eq.symm⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨h1,gt⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hsub : (J.filter fun x => L ≤ x.1) ⊆ old J b := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1,(lt_of_not_ge hL).trans_le h2⟩
  exact (card_le_card hsub).trans (by omega)

end PrefixChoice.Window.Game
