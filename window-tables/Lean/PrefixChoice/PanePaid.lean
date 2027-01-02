module
public import PrefixChoice.PaneGuard

/-!
# Every reduced challenge costs at most the actual reset count
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

def insideBill (J : Finset Slot) (i : ℕ) :=
  both (here J i) ∪ ((insert top (inner J i)).image fun b => (b,false))

noncomputable def claim (t : Chart α w) (e : Token) (J : Finset Slot) (i : ℕ) :
    Finset ((Fin (w i) → α) ⊕ Row) :=
  ((seen e J i).image (t.ink i)).image Sum.inl ∪ (insideBill J i).image Sum.inr

theorem size_inside (J : Finset Slot) (hi : 0 < i) (ht : top ∉ J) :
    #(insideBill J i) = 2 * #(here J i) + #(inner J i) + 1 := by
  have he : Disjoint (both (here J i)) ((insert top (inner J i)).image fun b => (b,false)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have ha : i = b.1 := (mem_filter.mp (mem_both.mp hx)).2
    rcases mem_insert.mp hb with rfl|h
    · exact hi.ne ha.symm
    exact (mem_filter.mp h).2.ne ha.symm
  rw [insideBill,card_union_of_disjoint he,size_both,card_image_of_injective,
    card_insert_of_notMem, Nat.add_assoc]
  · exact fun h => ht (mem_filter.mp h).1
  intro a b heq
  exact congrArg Prod.fst heq

theorem claim_size (t : Chart α w) (e : Token) (J : Finset Slot) (hi : 0 < i)
    (ht : top ∉ J) : #(claim t e J i) = fee t e J i := by
  unfold claim fee
  rw [card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective,size_inside J hi ht]
  · omega
  simp [disjoint_left]

variable {D : Finset Row} {z : Row}

theorem complete_mem {b : Slot} (hb : b ∈ complete D j) (a : Bool) : (b,a) ∈ D := by
  cases a
  · exact (mem_complete.mp hb).2.2.1
  exact (mem_complete.mp hb).2.2.2

theorem no_current (hsub : J ⊆ complete D j) : top ∉ J :=
  fun he => (lt_irrefl 0) (mem_complete.mp (hsub he)).1

theorem claim_bound (t : Chart α w) (hz : z ∈ D) (ht : (top,false) ∈ D)
    (hsub : J ⊆ complete D z.1.1) (hi : 0 < i) (hu : i < z.1.1) :
    fee t (mark z) J i ≤ #(D.image (ticket t i)) := by
  rw [← claim_size _ _ _ hi (no_current hsub)]
  apply card_le_card
  intro a ha
  rcases mem_union.mp ha with hx|hx
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hp,rfl⟩ := mem_image.mp hb
    rcases mem_seen.mp hp with rfl|⟨v,hv,hg,hq⟩
    · exact mem_image.mpr ⟨z,hz,by simp only [ticket,hu,ite_true]⟩
    refine mem_image.mpr ⟨(v,u.2),complete_mem (hsub hv) u.2,?_⟩
    simp only [ticket,hg,ite_true,mark]
    rw [hq]
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hb with h|h
  · obtain ⟨hm,he⟩ := mem_filter.mp (mem_both.mp h)
    refine mem_image.mpr ⟨b,complete_mem (hsub hm) b.2,?_⟩
    simp [ticket,he]
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rcases mem_insert.mp hv with rfl|hv'
  · exact mem_image.mpr ⟨_,ht,by simp [ticket,top,hi]⟩
  exact mem_image.mpr ⟨_,complete_mem (hsub (mem_filter.mp hv').1) false,
    by simp [ticket,not_lt.mpr (mem_filter.mp hv').2.le]⟩

theorem final_bound (g : Token → α) (hz : z ∈ D) (ht : both {top} ⊆ D)
    (hsub : J ⊆ complete D z.1.1) :
    finalLetters g (mark z) J ⊆ D.image (g ∘ mark) := by
  intro x hx
  rcases mem_union.mp hx with hh|hh
  · simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact mem_image.mpr ⟨(top,false),ht (mem_both.mpr (mem_singleton_self _)),rfl⟩
    exact mem_image.mpr ⟨(top,true),ht (mem_both.mpr (mem_singleton_self _)),rfl⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
  rcases mem_seen.mp hb with rfl|⟨u,hu,_,he⟩
  · exact mem_image_of_mem _ hz
  exact mem_image.mpr ⟨(u,b.2),complete_mem (hsub hu) b.2,by simp [mark,he]⟩

end PrefixChoice.Window.Game
