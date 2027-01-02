module
public import PrefixChoice.PaneOrder

/-!
# One event per split or guard column
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}


abbrev Event := ℕ × ℕ × ℕ

namespace Grid
variable (G : Grid) {s c v a : ℕ}

def blocks (m i : ℕ) := if G.size i < m then (m-1) / G.size i + 1 else 0

def gate (w : ℕ → ℕ) (c m i : ℕ) : Finset Event :=
  ((range (G.blocks m i)) ×ˢ (range (c * w (i+1)))).image fun z => (i+1,z)

def agenda (w : ℕ → ℕ) (c m h : ℕ) : Finset Event :=
  ((range m).image fun s => (0,s,0)) ∪ (range (h+1)).biUnion (G.gate w c m)

def time : Event → ℕ
  | (0,s,_) => 2*s+1
  | (i+1,k,_) => 2*(k*G.size i)

theorem split_mem (hs : s < m) : (0,s,0) ∈ G.agenda w c m h :=
  mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hs))

theorem earlier_gate (hs : s < m) (hi : i ≤ h) (hm : G.size i < m) (hl : j < c*w (i+1)) :
    (i+1,s / G.size i,j) ∈ G.agenda w c m h := by
  have hk : s / G.size i < G.blocks m i := by
    rw [blocks,ite_eq_left hm]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),
    mem_image_of_mem (fun z => (i+1,z))
      (mem_product.mpr ⟨mem_range.mpr hk,mem_range.mpr hl⟩)⟩)

theorem only_split (z) (hz : z ∈ G.agenda w c m h) (he : G.time z = G.time (0,s,0)) :
    z = (0,s,0) := by
  rcases mem_union.mp hz with hs|hg
  · obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    simp only [time] at he
    rw [show v = s by omega]
  obtain ⟨i,_,hx⟩ := mem_biUnion.mp hg
  obtain ⟨⟨v,l⟩,_,rfl⟩ := mem_image.mp hx
  simp only [time] at he
  omega

theorem agenda_size (w : ℕ → ℕ) (c m h : ℕ) :
    #(G.agenda w c m h) ≤ m + c * ∑ i ∈ range (h+1), G.blocks m i * w (i+1) := by
  apply le_trans (card_union_le _ _)
  refine Nat.add_le_add (card_image_le.trans (card_range _).le) (card_biUnion_le.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply le_trans card_image_le
  rw [card_product,card_range,card_range,Nat.mul_left_comm]

noncomputable def column (t : Chart α w) (f : G.Words α w) (h : ℕ) : Event → Token → α
  | (0,s,_) => G.splitCol t h s
  | (i+1,k,l) => G.guardCol t f h i (k*G.size i) l

theorem column_early (t : Chart α w) (f : G.Words α w) (h s : ℕ)
    (y) (hy : G.time y < G.time (0,s,0)) :
    G.column t f h y (s,false) = G.column t f h y (s,true) := by
  rcases y with ⟨_|i,v,l⟩
  · simp only [time] at hy
    simp only [column,splitCol,Function.comp_apply,G.early_view h (show v < s by omega)]
  simp only [time] at hy
  simp only [column,guardCol,Function.comp_apply,G.early_label t h i (show v*G.size i ≤ s by omega)]

end Grid

end PrefixChoice.Window.Game
