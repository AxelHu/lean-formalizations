module
public import PrefixChoice.PaneStair

/-!
# How coincidences remove an exterior symbol and a whole pair
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {a b L : ℕ} {f : Token → Y}

theorem price_raw [DecidableEq Y] (f : Token → Y) (e : Token) (J : Finset Slot) (i : ℕ) :
    #((seen e J i).image f) ≤ 1 + 2 * #(old J i) := by
  refine card_image_le.trans ((card_insert_le _ _).trans ?_)
  rw [card_product,card_univ,Fintype.card_bool]
  have : #((old J i).image Prod.fst) ≤ #(old J i) := card_image_le
  omega

theorem Flight.absorb_one [DecidableEq Y] (hs : Flight J b j L) (hi : i < b)
    (he : f e = f (b,false)) : #((seen e J i).image f) ≤ 2 * #(old J i) := by
  let V := (old J i).image Prod.fst ×ˢ (univ : Finset Bool)
  have hv : (seen e J i).image f ⊆ V.image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hy with rfl|hy
    · rw [he]
      have h1 : b ∈ (old J i).image Prod.fst :=
        mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hs.first,hi⟩)
      exact mem_image_of_mem _ (mem_product.mpr ⟨h1,mem_univ _⟩)
    exact mem_image_of_mem _ hy
  refine (card_le_card hv).trans (card_image_le.trans ?_)
  unfold V
  rw [card_product,card_univ,Fintype.card_bool]
  have : #((old J i).image Prod.fst) ≤ #(old J i) := card_image_le
  omega

theorem Flight.upperShells (hs : Flight J b j L) (hl : L < i) :
    #(old J i) + #(here J i) ≤ 2 ∧
    (j < i → #(old J i) + #(here J i) ≤ 1) := by
  have hd : Disjoint (old J i) (here J i) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hx).2.ne (mem_filter.mp hy).2
  rw [← card_union_of_disjoint hd]
  have hm (x) (hx : x ∈ old J i ∪ here J i) :
      x = (b,0) ∨ (x = (j,0) ∧ i ≤ j) := by
    obtain ⟨h1,h2⟩ : x ∈ J ∧ i ≤ x.1 := by
      rcases mem_union.mp hx with h|h
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
    rcases hs.all _ h1 with he|he|ha
    · exact .inl he
    · exact .inr ⟨he,by rw [he] at h2; exact h2⟩
    omega
  constructor
  · have he : old J i ∪ here J i ⊆ {(b,0),(j,0)} := by
      intro x hx
      simp only [mem_insert,mem_singleton]
      exact (hm x hx).imp id And.left
    exact (card_le_card he).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  intro hj
  have he : old J i ∪ here J i ⊆ {(b,0)} := by
    intro x hx
    exact mem_singleton.mpr ((hm x hx).resolve_right fun h => hj.not_ge h.2)
  exact (card_le_card he).trans (card_singleton _).le

theorem Flight.absorb_pair [DecidableEq Y] (hs : Flight J b j L)
    (he : f e = f (b,false)) (hp : ∀ u, f (j,u) = f (b,u)) :
    #((seen e J i).image f) ≤ 2+2*(L-i) := by
  let U := insert b ((range (L-i)).image fun k => i+1+k)
  let V := U ×ˢ (univ : Finset Bool)
  have aux (k) (hk : k ∈ U) (c : Bool) : f (k,c) ∈ V.image f :=
    mem_image_of_mem _ (mem_product.mpr ⟨hk,mem_univ _⟩)
  have hs' : (seen e J i).image f ⊆ V.image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_seen.mp hy with h|⟨v,hv,hi,he'⟩
    · rw [h,he]
      exact aux _ (mem_insert_self _ _) _
    have hy' : y = (v.1,y.2) := Prod.ext he'.symm rfl
    rw [hy']
    rcases hs.all v hv with rfl|rfl|h
    · exact aux _ (mem_insert_self _ _) _
    · rw [hp]
      exact aux _ (mem_insert_self _ _) _
    exact aux _ (mem_insert_of_mem (mem_image.mpr
      ⟨v.1-(i+1),mem_range.mpr (by omega),by omega⟩)) _
  refine (card_le_card hs').trans (card_image_le.trans ?_)
  unfold V
  rw [card_product,card_univ,Fintype.card_bool]
  have hu : #U ≤ (L-i)+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (card_range _).le) _)
  omega

end PrefixChoice.Window.Game
