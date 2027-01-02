module
public import PrefixChoice.PaneDeck

/-!
# The five-list criterion does not use the inner colours
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


/-- The innermost pair is fixed. At each old shell, its union with
that pair and any one more exterior letter is forbidden. -/
def Rungs (H : α → X → Prop) (f : Token → α) (h : ℕ) :=
  f (0,false) ≠ f (0,true) ∧
  ∀ i, 0 < i → ∀ e : Token, i < e.1 → e.1 ≤ h+1 → (e.1 = h+1 → e.2 = false) →
    ¬Visible H (duo f 0 ∪ insert (f e) (duo f i))

theorem one_bill (t : Chart α w) (e : Token) (x : Slot) (i : ℕ) :
    fee t e {x} i ≤ 4 := by
  have h1 := price_raw (t.ink i) e {x} i
  have h2 := count_parts {x} i
  rw [card_singleton] at h2
  unfold fee
  omega

theorem one_last (f : Token → α) (e : Token) (x : Slot) (hx : 0 < x.1) :
    finalLetters f e {x} = duo f 0 ∪ insert (f e) (duo f x.1) := by
  have he : seen e {x} 0 = {e,(x.1,false),(x.1,true)} := by
    ext y
    simp only [mem_seen,mem_singleton,exists_eq_left,hx,true_and,mem_insert]
    rcases y with ⟨_,_|_⟩ <;> simp [eq_comm]
  simp only [finalLetters,he,duo,image_insert,image_singleton]

theorem five_iff : Closed H t (2+2) 2 h ↔ Rungs H t.last h := by
  constructor
  · intro ht
    refine ⟨ht.1,?_⟩
    intro i hi e hu hh hs hv
    apply ht.unbounded_slots (J := {(i,0)}) hh hs (by simp)
    · intro b hb
      rw [mem_singleton.mp hb]
      exact ⟨hi,hu⟩
    · exact fun k _ _ => one_bill _ _ _ _
    rwa [one_last _ _ (i,0) hi]
  rintro ⟨h0,hv⟩
  refine ⟨h0,?_⟩
  intro e J hc
  have := hc.count
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show #J = 1 by omega)
  obtain ⟨hp,hlt,_⟩ := hc.slots _ (mem_singleton_self x)
  have h1 := hc.last
  rw [one_last _ _ _ hp] at h1
  exact hv _ hp e hlt hc.levels hc.star h1

end PrefixChoice.Window.Game
