module
public import PrefixChoice.PaneIterate

/-!
# A one-column bound independent of the number of allowed boxes
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


variable {T : Finset (ℕ → α)} {S : Finset Y} {f : ℕ → Y → α} {R : ℕ → Bool → Y}

theorem Packet.one (hm : Mesh H r) (hr : 2 ≤ r)
    (hc : Screen H S f K n) (hs : Packet S f n r 1 1 R) : r*2 ≤ K := by
  let g := fun x : Token => R x.1 x.2
  let V := range r ×ˢ (univ : Finset Bool)
  have hu (x : Token) (hx : x ∈ V) : x.1 < r := mem_range.mp (mem_product.mp hx).1
  have hi : Set.InjOn g ↑V := by
    intro x hx y hy he
    obtain ⟨h1,h2⟩ := hs.inj _ (hu _ hx) _ (hu _ hy) _ _ he
    exact Prod.ext h1 h2
  have he : #(V.image g) = r*2 := by
    rw [card_image_iff.mpr hi]
    unfold V
    rw [card_product,card_range,card_univ,Fintype.card_bool]
  rw [← he]
  apply hc
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hs.mem _ (hu _ hx) _
  intro i h1
  rw [image_image]
  apply hm
  rcases lt_or_eq_of_le h1 with hlt|rfl
  · have he' : V.image (f i ∘ g) ⊆ (range r).image (fun a => f i (R a false)) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨x.1,mem_range.mpr (hu _ hx),(hs.early _ (hu _ hx) _ _ hlt).symm⟩
    exact (card_le_card he').trans (card_image_le.trans (card_range _).le)
  have he' : V.image (f i ∘ g) ⊆ (univ : Finset Bool).image (fun b => f i (R 0 b)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x.2,mem_univ _,(hs.late _ (hu _ hx) _ 0 (by decide)).symm⟩
  exact (card_le_card he').trans (card_image_le.trans (by rw [card_univ,Fintype.card_bool]; exact hr))

theorem all_linear [Fintype α] (hm : Mesh H r) (hr : 2 ≤ r)
    (hk : K < r*2) (hc : Capped H T K n) :
    #(nodes T n) ≤ 1 + 2*(r*Fintype.card α^2)*n := by
  induction n with
  | zero => simpa using card_words T 0
  | succ n ih =>
    have hh := ih (hc.shorten (Nat.le_succ n))
    rw [Nat.mul_succ,← Nat.add_assoc]
    by_contra! he
    have hx : #((nodes T (n+1)).image (headPart (col n) (n+1-1))) +
        2*(r*Fintype.card α^(2*1)) < #(nodes T (n+1)) := by
      rw [head_nodes T (Nat.sub_le _ _),Nat.add_sub_cancel,mul_one]
      omega
    obtain ⟨_,hs⟩ := packet _ _ _ _ _ (by omega : 0 < r) hx
    exact hk.not_ge (hs.one hm hr hc.screen)

end PrefixChoice.Window.Game
