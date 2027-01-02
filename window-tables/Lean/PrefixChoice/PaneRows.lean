module
public import PrefixChoice.PaneChart

/-!
# Turning a challenge into actual distinct rows
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

abbrev Row := Slot × Bool

def mark (x : Row) : Token := (x.1.1,x.2)

def both (J : Finset Slot) : Finset Row := J ×ˢ (univ : Finset Bool)

def top : Slot := (0,0)

def singles (p : ℕ) (e : Token) : Finset Row :=
  (range p).image fun j => ((e.1,j),e.2)

def chosen (p : ℕ) (e : Token) (J : Finset Slot) :=
  singles p e ∪ both (insert top J)

theorem mem_singles {x : Row} :
    x ∈ singles p e ↔ mark x = e ∧ x.1.2 < p := by
  rcases x with ⟨⟨a,b⟩,c⟩
  cases e
  simp [singles,mark]
  grind

theorem mem_both {x : Row} : x ∈ both J ↔ x.1 ∈ J := by simp [both]

theorem size_both (J : Finset Slot) : #(both J) = 2 * #J := by
  simp [both,Nat.mul_comm]

theorem size_singles (p : ℕ) (e : Token) : #(singles p e) = p := by
  unfold singles
  rw [card_image_of_injective,card_range]
  intro x y
  simp

theorem Challenge.seed_pos (hc : Challenge H t r d h e J) (hd : 2 ≤ d) : 0 < e.1 := by
  have hn := hc.count
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #J by omega)
  exact lt_trans (hc.slots b hb).1 (hc.slots b hb).2.1

theorem Challenge.slot_below (hc : Challenge H t r d h e J) (hd : 2 ≤ d)
    {b : Slot} (hb : b ∈ insert top J) : b.1 < e.1 := by
  rcases mem_insert.mp hb with rfl|h'
  · exact hc.seed_pos hd
  exact (hc.slots b h').2.1

theorem Challenge.no_top (hc : Challenge H t r d h e J) : top ∉ J := by
  intro h'
  exact (lt_irrefl 0) (hc.slots top h').1

theorem Challenge.size (hc : Challenge H t r d h e J) (hd : 2 ≤ d) (p : ℕ) :
    #(chosen p e J) = p + 2*d := by
  have ht := hc.count
  have hs : Disjoint (singles p e) (both (insert top J)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hz := hc.slot_below hd (mem_both.mp hy)
    exact hz.ne (congrArg Prod.fst (mem_singles.mp hx).1)
  rw [chosen,card_union_of_disjoint hs,size_singles,size_both,card_insert_of_notMem hc.no_top,ht]

theorem Challenge.final_visible (hc : Challenge H t r d h e J) {g : Row → α}
    (hg : ∀ x ∈ chosen p e J, g x = t.last (mark x)) :
    Visible H ((chosen p e J).image g) := by
  apply hc.last.mono
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  rw [hg x hx]
  rcases mem_union.mp hx with h1|h2
  · rw [(mem_singles.mp h1).1]
    exact mem_union_right _ (mem_image_of_mem _ (outer_seen _ _ _))
  rcases mem_insert.mp (mem_both.mp h2) with h0|h0
  · refine mem_union_left _ ?_
    simp only [mark,h0,top]
    cases x.2 <;> simp
  exact mem_union_right _ (mem_image_of_mem _ (old_seen h0 (hc.slots _ h0).1 _))

theorem collapsed (J : Finset Slot) (g : Row → α)
    (h : ∀ x ∈ both J, g x = g (x.1,false)) :
    #((both J).image g) ≤ #J := by
  refine le_trans (b := #(J.image fun z => g (z,false))) (card_le_card ?_) card_image_le
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨y.1,mem_both.mp hy,(h y hy).symm⟩

theorem Challenge.early (hc : Challenge H t r d h e J) {g : Row → α}
    (hg : ∀ x ∈ both (insert top J), g x = g (x.1,false)) :
    #((chosen p e J).image g) ≤ d+p := by
  rw [chosen,image_union]
  have ht := hc.count
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := singles p e) (f := g)
  rw [size_singles] at h1
  have h2 := collapsed _ _ hg
  rw [card_insert_of_notMem hc.no_top] at h2
  omega

end PrefixChoice.Window.Game
