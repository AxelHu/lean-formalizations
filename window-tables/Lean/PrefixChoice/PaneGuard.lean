module
public import PrefixChoice.PaneRenumber

/-!
# The counts actually tested when entering a child group
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

/-- For a reset at shell i use the external colour outside, a row
identity on the shell itself, and the unsplit parent inside. -/
def ticket (t : Chart α w) (i : ℕ) (x : Row) : (Fin (w i) → α) ⊕ Row :=
  if i < x.1.1 then Sum.inl (t.ink i (mark x))
  else Sum.inr (x.1, if x.1.1 < i then false else x.2)

def complete (D : Finset Row) (u : ℕ) :=
  (D.image Prod.fst).filter fun b =>
    0 < b.1 ∧ b.1 < u ∧ (b,false) ∈ D ∧ (b,true) ∈ D

theorem mem_complete {D : Finset Row} {b : Slot} :
    b ∈ complete D i ↔ 0 < b.1 ∧ b.1 < i ∧ (b,false) ∈ D ∧ (b,true) ∈ D := by
  rw [complete,mem_filter]
  exact and_iff_right_of_imp fun hb => mem_image_of_mem Prod.fst hb.2.2.1

def joined (D : Finset Row) (u : ℕ) (x : Row) : Prop :=
  x.1.1 < u ∧ x.2 = true ∧ (x.1,false) ∈ D

variable {D : Finset Row}

theorem unjoined_inj (t : Chart α w) (hix : ∀ x ∈ D, x.1.1 ≤ i) :
    Set.InjOn (ticket t i) ↑(D.filter fun x => ¬joined D i x) := by
  intro x hx y hy he
  obtain ⟨hu,hv⟩ := mem_filter.mp hx
  obtain ⟨hw,hz⟩ := mem_filter.mp hy
  simp only [ticket,not_lt.mpr (hix x hu),not_lt.mpr (hix y hw),ite_false,
    Sum.inr.injEq,Prod.mk.injEq] at he
  refine Prod.ext he.1 ?_
  by_cases hh : x.1.1 < i
  · have hh' : y.1.1 < i := by rw [← he.1]; exact hh
    by_contra hne
    cases hb : x.2 <;> cases hc : y.2
    · exact hne (hb.trans hc.symm)
    · apply hz
      exact ⟨hh',hc,by rw [← he.1,← hb]; exact hu⟩
    · apply hv
      exact ⟨hh,hb,by rw [he.1,← hc]; exact hw⟩
    exact hne (hb.trans hc.symm)
  have hh' : ¬y.1.1 < i := by rw [← he.1]; exact hh
  simpa only [hh,hh',ite_false] using he.2

theorem guard_count (t : Chart α w) (hix : ∀ x ∈ D, x.1.1 ≤ i)
    (hz : ∀ x ∈ D, x.1.1 = 0 → x.1 = top) :
    #D ≤ #(D.image (ticket t i)) + #(complete D i) + 1 := by
  have ha : #(D.filter fun x => ¬joined D i x) ≤ #(D.image (ticket t i)) := by
    apply card_le_card_of_injOn (ticket t i) _ (unjoined_inj t hix)
    intro x hx
    exact mem_image_of_mem _ (mem_filter.mp hx).1
  have hb : #(D.filter (joined D i)) ≤ #(insert top (complete D i)) := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨hm,hl,he,hf⟩ := mem_filter.mp hx
      rcases Nat.eq_zero_or_pos x.1.1 with h0|hp
      · exact mem_insert.mpr (.inl (hz _ hm h0))
      exact mem_insert_of_mem (mem_complete.mpr ⟨hp,hl,hf,by rw [← he]; exact hm⟩)
    intro x hx y hy hxy
    exact Prod.ext hxy ((mem_filter.mp hx).2.2.1.trans (mem_filter.mp hy).2.2.1.symm)
  have ht := hb.trans (card_insert_le _ _)
  have hr := card_filter_add_card_filter_not (s := D) (joined D i)
  omega

end PrefixChoice.Window.Game
