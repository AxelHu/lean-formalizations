module
public import PrefixChoice.PaneLabels

/-!
# From a family of guard words to the cap at one split
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


theorem cheaper {V : Type} [DecidableEq X] [DecidableEq Y] (D : Finset V)
    (f : V → X) (g : V → Y) (he : ∀ x y, f x = f y → g x = g y) :
    #(D.image g) ≤ #(D.image f) := by
  by_cases h : Nonempty V
  · obtain ⟨v⟩ := h
    let r (a : X) := if h : ∃ x, f x = a then h.choose else v
    have hr (x : V) : g (r (f x)) = g x := by
      have hx : ∃ z, f z = f x := ⟨x,rfl⟩
      simp only [r,dite_eq_left hx]
      exact he _ _ hx.choose_spec
    apply card_le_card_of_surjOn (g ∘ r)
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨_,mem_image_of_mem f hx,hr x⟩
  have hd : D = ∅ := eq_empty_of_forall_notMem (fun x _ => h ⟨x⟩)
  simp only [hd,image_empty,card_empty,le_refl]

theorem Separates.bill {V : Type} [DecidableEq V] {f : ℕ → V → α}
    (hs : Separates H r m f) (D : Finset V) (hv : ∀ i < m, Visible H (D.image (f i))) :
    #D ≤ r := by
  by_contra! he
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show r+1 ≤ #D from he)
  obtain ⟨i,hi,hb⟩ := hs A hc
  exact hb ((hv i hi).mono (image_mono _ ha))

namespace Grid
variable (G : Grid) {s : ℕ} {D : Finset Token}

abbrev Words (α : Type) (w : ℕ → ℕ) := ∀ i, ℕ → G.Label α w i → α

noncomputable def splitCol (t : Chart α w) (h s : ℕ) :=
  (t.last ∘ mark) ∘ G.view h s

noncomputable def guardCol (t : Chart α w) (f : G.Words α w) (h i v l : ℕ) :=
  (f i l) ∘ G.label t h i v

theorem local_cap (ht : Closed H t r d h) (hr : 1 ≤ r) (hd : 2 ≤ d)
    (hu : m ≤ G.size (h+1)) (hm : inside D m) (hs : Latest D s)
    (f : G.Words α w) (c : ℕ)
    (hf : ∀ i, Separates H r (c * w (i+1)) (f i))
    (hg : ∀ i, i ≤ h → G.size i < m → ∀ l < c * w (i+1),
      Visible H (D.image (G.guardCol t f h i (G.start i s) l)))
    (hv : Visible H (D.image (G.splitCol t h s))) : #D ≤ r+d-1 := by
  have hsm : s < m := hm _ hs.1.1
  rw [← card_image_iff.mpr (G.view_inj hs h)]
  refine ht.split_active hr hd (G.real_rows hsm hm hu) (G.current_rows hs.1 h) ?_
    (by rw [image_image]; exact hv)
  intro i hi hh he
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨z,hz,hl⟩ := he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hix : i < G.level s x.1 := hl
    have hs' := G.active hsm (hm x hx) hix
    rw [image_image]
    apply le_trans (cheaper D (G.label t h i (G.start i s)) _
      (fun _ _ he' => G.label_refines (by omega) he'))
    refine (hf i).bill _ ?_
    intro l hlt
    rw [image_image]
    exact hg i (by omega) hs' l hlt

end Grid

end PrefixChoice.Window.Game
