module
public import PrefixChoice.PaneRows

/-!
# The outer colours and the collapsed inner rows share one budget
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

theorem here_rows (i : ℕ) (J : Finset Slot) (g : Row → α) :
    #((both (here J i)).image g) ≤ 2 * #(here J i) := by
  rw [← size_both]
  exact card_image_le

theorem Challenge.read_column (hc : Challenge H t r d h e J)
    {g : Row → α} {v : Fin (w i)} (hi : 0 < i) (he : i < e.1)
    (hout : ∀ x ∈ chosen p e J, i < x.1.1 → g x = t.ink i (mark x) v)
    (hin : ∀ x ∈ both (insert top J), x.1.1 < i → g x = g (x.1,false)) :
    #((chosen p e J).image g) ≤ r := by
  let U := (seen e J i).image (t.ink i)
  let V := (both (here J i)).image g
  let W := (both (insert top (inner J i))).image g
  have hsub : (chosen p e J).image g ⊆ (U.image (fun a => a v) ∪ V) ∪ W := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have ext (hxi : i < x.1.1) (hvis : mark x ∈ seen e J i) :
        g x ∈ U.image fun z => z v :=
      mem_image.mpr ⟨_,mem_image_of_mem _ hvis,(hout x hx hxi).symm⟩
    rcases mem_union.mp hx with h1|h2
    · have h' := (mem_singles.mp h1).1
      exact mem_union_left _ (mem_union_left _ (ext
        ((congrArg Prod.fst h').symm ▸ he) (h'.symm ▸ outer_seen _ _ _)))
    rcases mem_insert.mp (mem_both.mp h2) with h0|h0
    · exact mem_union_right _ (mem_image_of_mem _ (mem_both.mpr (mem_insert.mpr (.inl h0))))
    rcases lt_trichotomy i x.1.1 with hlt|heq|hgt
    · exact mem_union_left _ (mem_union_left _ (ext hlt (old_seen h0 hlt _)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _
        (mem_both.mpr (mem_filter.mpr ⟨h0,heq⟩))))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_both.mpr
        (mem_insert_of_mem (mem_filter.mpr ⟨h0,hgt⟩))))
  have hw : #W ≤ #(inner J i)+1 := by
    apply le_trans _ (card_insert_le top (inner J i))
    apply collapsed
    intro x hx
    rcases mem_insert.mp (mem_both.mp hx) with h0|h0
    · exact hin _ (mem_both.mpr (mem_insert.mpr (.inl h0))) (by rw [h0]; exact hi)
    exact hin _ (mem_both.mpr (mem_insert_of_mem (mem_filter.mp h0).1)) (mem_filter.mp h0).2
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (here_rows i J g))) hw).trans ?_
  rw [← Nat.add_assoc]
  exact hc.cuts i hi he

end PrefixChoice.Window.Game
