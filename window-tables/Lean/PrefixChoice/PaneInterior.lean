module
public import PrefixChoice.PaneTriple

/-!
# Bounded fibres at every remaining inner cut
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {L : ℕ} {B : ℕ → ℕ}

/-- The clipped level and the branch remain readable from the colour
of each active shell. No decoder for the exterior symbol is needed. -/
def Interior (t : Chart α w) (L h : ℕ) : Prop :=
  ∀ i, 0 < i → i < L → ∃ f : (Fin (w i) → α) → Token,
    ∀ j, i < j → j ≤ h → ∀ b, f (t.ink i (j,b)) = (min j L,b)

def clip (L : ℕ) (x : Slot) := min x.1 L

theorem price_inner (hc : Challenge H t (d+2) d h e J)
    (hint : Interior t L h) (hi : 0 < i) (hiL : i < L) :
    2 * #((old J i).image (clip L)) ≤ #((seen e J i).image (t.ink i)) := by
  obtain ⟨f,hf⟩ := hint i hi hiL
  let U := (old J i).image (clip L)
  have hle : #(U ×ˢ (univ : Finset Bool)) ≤ #((seen e J i).image (t.ink i)) := by
    apply card_le_card_of_surjOn f
    intro x hx
    obtain ⟨b,hb,hx'⟩ := mem_image.mp (mem_product.mp hx).1
    obtain ⟨hb',he⟩ := mem_filter.mp hb
    have hu := (hc.slots b hb').2.1
    have hh := hc.levels
    refine ⟨t.ink i (b.1,x.2),mem_image_of_mem _ (old_seen hb' he x.2),?_⟩
    rw [hf b.1 he (by omega)]
    exact Prod.ext hx' rfl
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm] at hle
  exact hle

theorem clip_bound (hhi : #(J.filter fun x => L ≤ x.1) ≤ 2)
    (hhere : ∀ a, i < a → a < L → #(here J a) ≤ 2) :
    #(old J i) ≤ 2 * #((old J i).image (clip L)) := by
  refine card_le_mul_card_image_of_maps_to (f := clip L)
    (fun _ hx => mem_image_of_mem _ hx) 2 ?_
  intro a ha
  obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
  have hix := (mem_filter.mp hx).2
  unfold clip at hxa
  by_cases hh : a = L
  · refine le_trans (card_le_card ?_) hhi
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    unfold clip at he
    exact mem_filter.mpr ⟨(mem_filter.mp hy').1,by omega⟩
  refine le_trans (card_le_card ?_) (hhere a (by omega) (by omega))
  intro y hy
  obtain ⟨hy',he⟩ := mem_filter.mp hy
  unfold clip at he
  exact mem_filter.mpr ⟨(mem_filter.mp hy').1,by omega⟩

theorem Challenge.low (hc : Challenge H t (d+2) d h e J)
    (hint : Interior t L h) (hhi : #(J.filter fun x => L ≤ x.1) ≤ 2) :
    ∀ i, i < L → #(here J i) ≤ 2 := by
  by_contra! hh
  obtain ⟨b,hb,hb'⟩ := hh
  let U := (range L).filter fun j => 2 < #(here J j)
  have hu : U.Nonempty := ⟨b,mem_filter.mpr ⟨mem_range.mpr hb,hb'⟩⟩
  let a := U.max' hu
  have ha : a ∈ U := max'_mem _ _
  obtain ⟨ha',hh⟩ := mem_filter.mp ha
  have hn := card_pos.mp (show 0 < #(here J a) by omega)
  have hm : #(old J a) ≤ 2 * #((old J a).image (clip L)) := by
    apply clip_bound hhi
    intro j haj hjL
    by_contra! hg
    exact haj.not_ge (le_max' U _ (mem_filter.mpr ⟨mem_range.mpr hjL,hg⟩))
  have hx := hm.trans (price_inner hc hint (hc.limits hn).1 (mem_range.mp ha'))
  have := hc.pay hn
  omega

theorem closed_interior (h0 : t.last (0,false) ≠ t.last (0,true))
    (hext : Exterior t L h B) (hint : Interior t L h)
    (hL : 1 ≤ L) (hd : 2*L+1 < d) : Closed H t (d+2) d h := by
  refine ⟨h0,?_⟩
  intro e J hc
  have hh := hc.high hext (by omega)
  have hl := hc.low hint hh
  have hu : #J ≤ 2 * #(range L) := by
    apply card_le_mul_card_image_of_maps_to (f := fun b => clip L b - 1)
    · intro x _
      apply mem_range.mpr
      unfold clip
      omega
    intro b hb
    have ht := mem_range.mp hb
    by_cases hu : b+1 = L
    · refine le_trans (card_le_card ?_) hh
      intro x hx
      obtain ⟨hx',hf⟩ := mem_filter.mp hx
      have hp := (hc.slots _ hx').1
      unfold clip at hf
      exact mem_filter.mpr ⟨hx',by omega⟩
    refine le_trans (card_le_card ?_) (hl (b+1) (by omega))
    intro x hx
    obtain ⟨hx',hf⟩ := mem_filter.mp hx
    have hp := (hc.slots _ hx').1
    unfold clip at hf
    exact mem_filter.mpr ⟨hx',by omega⟩
  rw [card_range] at hu
  have := hc.count
  omega

end PrefixChoice.Window.Game
