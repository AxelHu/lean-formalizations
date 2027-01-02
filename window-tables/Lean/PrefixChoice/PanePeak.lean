module
public import PrefixChoice.PaneSound

/-!
# The largest occupied shells of a challenge
-/

@[expose] public section
namespace PrefixChoice.Window.Game
open Finset
open scoped Classical

variable {α X Y : Type} {H : α → X → Prop} {w : ℕ → ℕ}
  {p r d h i j n m K : ℕ} {t : Chart α w} {e : Token} {J : Finset Slot}

def Outer (J : Finset Slot) (a : ℕ) := (here J a).Nonempty ∧ old J a = ∅

theorem occupied_top (hj : J.Nonempty) : ∃ a, Outer J a := by
  let U := J.image Prod.fst
  have hu : U.Nonempty := hj.image _
  let a := U.max' hu
  have ha : a ∈ J.image Prod.fst := U.max'_mem hu
  obtain ⟨x,hx,he⟩ := mem_image.mp ha
  refine ⟨a,⟨x,mem_filter.mpr ⟨hx,he.symm⟩⟩,?_⟩
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hh,hl⟩ := mem_filter.mp hy
  exact hl.not_ge (le_max' U _ (mem_image_of_mem Prod.fst hh))

theorem Outer.bound (hmax : Outer J i) (x : Slot) (hx : x ∈ J) : x.1 ≤ i := by
  by_contra! hh
  have h' : x ∈ old J i := mem_filter.mpr ⟨hx,hh⟩
  rw [hmax.2] at h'
  exact notMem_empty _ h'

theorem Outer.next {i j : ℕ} (hi : Outer J i) (hj : Outer (inner J i) j) :
    j < i ∧ here J j = here (inner J i) j ∧ old J j = here J i := by
  obtain ⟨b,hb⟩ := hj.1
  obtain ⟨h1,h2⟩ := mem_filter.mp hb
  have hlt : j < i := h2.symm ▸ (mem_filter.mp h1).2
  refine ⟨hlt,?_,?_⟩
  · ext x
    simp only [here,inner,mem_filter]
    grind
  ext x
  simp only [old,here,mem_filter]
  constructor
  · rintro ⟨hx,gt⟩
    have hle := hi.bound _ hx
    exact ⟨hx,le_antisymm (le_of_not_gt fun g =>
      gt.not_ge (hj.bound _ (mem_filter.mpr ⟨hx,g⟩))) hle⟩
  rintro ⟨hx,he⟩
  exact ⟨hx,he ▸ hlt⟩

theorem Challenge.limits (hc : Challenge H t r d h e J) (hn : (here J i).Nonempty) :
    0 < i ∧ i < e.1 ∧ i ≤ h := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨h1,rfl⟩ := mem_filter.mp hx
  obtain ⟨ha,hb,_⟩ := hc.slots _ h1
  have := hc.levels
  exact ⟨ha,hb,by omega⟩

theorem Challenge.pay (hc : Challenge H t (d+p) d h e J) (hn : (here J i).Nonempty) :
    #((seen e J i).image (t.ink i)) + #(here J i) ≤ p + #(old J i) := by
  obtain ⟨ha,hb,_⟩ := hc.limits hn
  rw [← fee_iff,hc.count]
  exact hc.cuts i ha hb

theorem Challenge.peak (hc : Challenge H t (d+p) d h e J) (ha : Outer J i) :
    #(here J i)+1 ≤ p := by
  have hx := hc.pay ha.1
  rw [ha.2,card_empty] at hx
  have ht := card_pos.mpr ((show (seen e J i).Nonempty from
    ⟨_,outer_seen _ _ _⟩).image (t.ink i))
  omega

theorem automatically_closed (hp : p ≤ 1) (hd : 2 ≤ d)
    (ha : t.last (0,false) ≠ t.last (0,true)) :
    Closed H t (d+p) d h := by
  refine ⟨ha,?_⟩
  intro e J hc
  have := hc.count
  obtain ⟨i,hi⟩ := occupied_top (card_pos.mp (show 0 < #J by omega))
  have := hc.peak hi
  have := card_pos.mpr hi.1
  omega

theorem seen_pair {a : ℕ} (hn : (here J a).Nonempty) (hi : i < a) (c : Bool) :
    (a,c) ∈ seen e J i := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨h1,rfl⟩ := mem_filter.mp hx
  exact old_seen h1 hi c

theorem cost_pair {a : ℕ} (e : Token) (hn : (here J a).Nonempty) (hi : i < a)
    (ht : t.ink i (a,false) ≠ t.ink i (a,true)) :
    2 ≤ #((seen e J i).image (t.ink i)) := by
  have hs : {t.ink i (a,false),t.ink i (a,true)} ⊆ (seen e J i).image (t.ink i) := by
    apply insert_subset (mem_image_of_mem _ (seen_pair hn hi _))
    exact singleton_subset_iff.mpr (mem_image_of_mem _ (seen_pair hn hi _))
  simpa only [card_pair ht] using card_le_card hs

end PrefixChoice.Window.Game
