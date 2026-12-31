module
public import CommutingLifts.LieVerticesJoinPair

/-!
# All insertions in a flag of codimension one have the same position
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential

namespace Flags.Partition

variable {X K : Type}
namespace Path

open Matrix

variable [LinearOrder X] [Fintype X] [Nonempty X]

variable {x : Full (Setoid X)} {s t u v : Setoid X}

def Room (x : Full (Setoid X)) (s : Setoid X) :=
  s ∉ x.val ∧ Valid ⊥ ⊤ (insert s x.val)

def fill (x : Full (Setoid X)) (s : {s // Room x s}) : Full (Setoid X) :=
  ⟨insert s.val x.val,s.property.2⟩

omit [LinearOrder X] [Fintype X] [Nonempty X] in
theorem fill_injective (x : Full (Setoid X)) : Function.Injective (fill x) := by
  intro s t h
  have ht : s.val ∈ (fill x t).val := by rw [← h]; exact mem_insert_self _ _
  exact Subtype.ext ((mem_insert.mp ht).resolve_right s.property.1)

omit [LinearOrder X] [Fintype X] [Nonempty X] in
theorem split (h : Room x s) (hu : u ∈ x.val) : u < s ∨ s < u :=
  comparable (fill x ⟨s,h⟩) (mem_insert_of_mem hu) (mem_insert_self _ _)
    (by rintro rfl; exact h.1 hu)

def Near (x : Full (Setoid X)) := x.val.card + 1 = Fintype.card X

theorem line_gap (h : Room x s) (hu : u ∈ x.val) : line s ≠ line u := by
  rcases split h hu with he|he
  · exact (line_strict he).ne'
  · exact (line_strict he).ne

theorem same (hn : Near x) (hs : Room x s) (ht : Room x t) : line s = line t := by
  have h : (fill x ⟨s,hs⟩).val.card = Fintype.card X :=
    (card_insert_of_notMem hs.1).trans hn
  obtain ⟨a,ha,e⟩ := covers h (line t)
  rcases mem_insert.mp ha with he|he
  · exact (congrArg line (show a = s from he)).symm.trans e
  · exact False.elim (line_gap ht he e.symm)

theorem pos (hn : Near x) (hs : Room x s) (ht : Room x t) :
    position x.val s = position x.val t := by
  have he := same hn hs ht
  unfold position
  congr 1
  apply filter_congr
  intro i hi
  rcases split hs hi with h|h <;> rcases split ht hi with k|k
  · exact iff_of_true h k
  · exact False.elim ((line_strict (lt_trans k h)).ne he.symm)
  · exact False.elim ((line_strict (lt_trans h k)).ne he)
  · exact iff_of_false h.not_gt k.not_gt

structure Hole (x : Full (Setoid X)) (u v : Setoid X) : Prop where
  below : u ∈ x.val
  above : v ∈ x.val
  disjoint : ∀ a ∈ x.val, a ≤ u ∨ v ≤ a
  middle : ∃ b, u < b ∧ b < v

theorem find (h : Room x s) : ∃ u v, Hole x u v := by
  have hb : (x.val.filter (· < s)).Nonempty :=
    ⟨⊥,mem_filter.mpr ⟨x.property.first,(split h x.property.first).resolve_right
      (not_lt_of_ge bot_le)⟩⟩
  have ht : (x.val.filter (s < ·)).Nonempty :=
    ⟨⊤,mem_filter.mpr ⟨x.property.last,(split h x.property.last).resolve_left
      (not_lt_of_ge le_top)⟩⟩
  obtain ⟨u,hu,lo⟩ := exists_max_image _ line hb
  obtain ⟨v,hv,hi⟩ := exists_min_image _ line ht
  obtain ⟨hu,h₁⟩ := mem_filter.mp hu
  obtain ⟨hv,h₂⟩ := mem_filter.mp hv
  refine ⟨u,v,hu,hv,?_,s,h₁,h₂⟩
  intro a ha
  rcases split h ha with e|e
  · left
    by_contra k
    exact (lo _ (mem_filter.mpr ⟨ha,e⟩)).not_gt (line_strict
      (lt_of_le_not_ge ((x.property.total u hu _ ha).resolve_right k) k))
  · right
    by_contra k
    exact (hi _ (mem_filter.mpr ⟨ha,e⟩)).not_gt (line_strict
      (lt_of_le_not_ge ((x.property.total a ha _ hv).resolve_right k) k))

end Path
end Flags.Partition

end LieVertices

end
end CommutingLifts
