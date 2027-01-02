module
public import PrefixChoice.PanePaid

/-!
# The local rule for the grouped construction
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

/-- Rows actually selected at a splitting time. Their identifiers are
unbounded. A member of the exterior shell h+1 uses one symbol per row
and can be given a separate slot even if its sibling is present. -/
def Legit (D : Finset Row) (h : ℕ) :=
  ∀ x ∈ D, x.1.1 ≤ h+1 ∧ (x.1.1 = 0 → x.1 = top) ∧
       (x.1.1 = h+1 → x.2 = false)

variable {D : Finset Row}

theorem outermost (hr : 1 ≤ r) (hd : 2 ≤ d) (hs : Legit D h)
    (hn : r+d-1 < #D) :
    ∃ z ∈ D, 0 < z.1.1 ∧ z.1.1 ≤ h+1 ∧ ∀ x ∈ D, x.1.1 ≤ z.1.1 := by
  have hp : (D.image fun x => x.1.1).Nonempty :=
    (card_pos.mp (show 0 < #D by omega)).image _
  let M := (D.image fun x => x.1.1).max' hp
  have hm : M ∈ D.image fun x => x.1.1 := max'_mem _ _
  obtain ⟨z,hz,he⟩ := mem_image.mp hm
  have hl (x) (hx : x ∈ D) : x.1.1 ≤ z.1.1 := by
    rw [he]
    exact le_max' (D.image fun v => v.1.1) _ (mem_image_of_mem (fun v : Row => v.1.1) hx)
  refine ⟨z,hz,?_,(hs _ hz).1,hl⟩
  by_contra! h0
  have hsub : D ⊆ both {top} := by
    intro x hx
    rw [mem_both,mem_singleton]
    exact (hs x hx).2.1 (Nat.eq_zero_of_le_zero ((hl x hx).trans h0))
  have he' := card_le_card hsub
  rw [size_both,card_singleton] at he'
  omega

/-- The challenge row at the largest occupied shell is chosen only
after the entire set D has been observed. -/
theorem Closed.split_active (ht : Closed H t r d h) (hr : 1 ≤ r) (hd : 2 ≤ d)
    (hs : Legit D h) (hnew : both {top} ⊆ D)
    (hc : ∀ i, 0 < i → i ≤ h+1 → (∃ x ∈ D, i ≤ x.1.1) → #(D.image (ticket t i)) ≤ r)
    (hv : Visible H (D.image (t.last ∘ mark))) :
    #D ≤ r+d-1 := by
  by_contra! hn
  obtain ⟨z,hz,hp,hu,hl⟩ := outermost hr hd hs hn
  have hm := guard_count t hl (fun x hx => (hs x hx).2.1)
  have hmx := hc _ hp hu ⟨z,hz,le_rfl⟩
  obtain ⟨J,hj,hk⟩ := exists_subset_card_eq (show d-1 ≤ #(complete D z.1.1) by omega)
  refine ht.unbounded_slots (e := mark z) (J := J) hu (hs _ hz).2.2 (by omega)
    (fun b hb => ⟨(mem_complete.mp (hj hb)).1,(mem_complete.mp (hj hb)).2.1⟩)
    ?_ (hv.mono (final_bound _ hz hnew hj))
  intro i hi he
  have ht' : (top,false) ∈ D := hnew (mem_both.mpr (mem_singleton_self _))
  exact (claim_bound _ hz ht' hj hi he).trans (hc _ hi (he.le.trans hu)
    ⟨z,hz,he.le⟩)

theorem Closed.split (ht : Closed H t r d h) (hr : 1 ≤ r) (hd : 2 ≤ d)
    (hs : Legit D h) (hnew : both {top} ⊆ D)
    (hc : ∀ i, 0 < i → i ≤ h+1 → #(D.image (ticket t i)) ≤ r)
    (hv : Visible H (D.image (t.last ∘ mark))) :
    #D ≤ r+d-1 := by
  exact ht.split_active hr hd hs hnew (fun i hi hu _ => hc i hi hu) hv

/-- A reset is tested with actual functions whose domain is the
set of tickets. It suffices to separate all r+1 distinct tickets. -/
theorem separate {Z : Type} [DecidableEq Z] {tag : Row → Z} {f : ℕ → Z → α}
    (he : ∀ B ⊆ D.image tag, #B = r+1 → ∃ i < n, ¬Visible H (B.image (f i)))
    (hv : ∀ i < n, Visible H (D.image (f i ∘ tag))) :
    #(D.image tag) ≤ r := by
  by_contra! hm
  obtain ⟨B,hb,hs⟩ := exists_subset_card_eq hm
  obtain ⟨i,hi,he'⟩ := he B hb hs
  have ha := hv i hi
  rw [← image_image] at ha
  exact he' (ha.mono (image_mono _ hb))

theorem Closed.reset (ht : Closed H t r d h) (hr : 1 ≤ r) (hd : 2 ≤ d)
    (hs : Legit D h) (hnew : both {top} ⊆ D)
    (m : ℕ → ℕ) (f : ∀ i, ℕ → ((Fin (w i) → α) ⊕ Row) → α)
    (he : ∀ i, 0 < i → i ≤ h+1 → ∀ B ⊆ D.image (ticket t i),
      #B = r+1 → ∃ a < m i, ¬Visible H (B.image (f i a)))
    (hc : ∀ i, 0 < i → i ≤ h+1 → ∀ a < m i,
      Visible H (D.image (f i a ∘ ticket t i)))
    (hv : Visible H (D.image (t.last ∘ mark))) :
    #D ≤ r+d-1 :=
  ht.split hr hd hs hnew (fun i hi hu => separate (he i hi hu) (hc i hi hu)) hv

end PrefixChoice.Window.Game
