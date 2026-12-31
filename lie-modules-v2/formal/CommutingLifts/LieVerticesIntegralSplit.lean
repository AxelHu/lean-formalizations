module
public import CommutingLifts.LieVerticesIntegralDegree
public import CommutingLifts.LieVerticesComplementFlags

/-!
# Cutting the flag matching at an antichain of complements
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module
namespace Flags.Integral.Split

variable {D : Type} [Lattice D] {l z r : D}
variable (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t)

def idle (l r : D) : Rule l r where
  key x := x.val.card
  point _ := none
  monotone _ _ := card_le_card
  same _ _ h e := ⟨rfl,fun _ => Subtype.ext (eq_of_subset_of_card_le h e.ge)⟩
  toggle _ _ h := by contradiction

abbrev Pair (l z r : D) :=
  Σ y : Complement l z r, Chain l y.val × Chain y.val r

def join (i : Pair l z r) : Chain l r := Cut.concat i.2.1 i.2.2

theorem weight (i : Pair l z r) : rank (join i) = rank i.2.1 + rank i.2.2 :=
  Cut.rank_concat _ _

include anti in
theorem injective : Function.Injective (join (l := l) (z := z) (r := r)) := by
  rintro ⟨y,x,v⟩ ⟨t,u,w⟩ (h : Cut.concat x v = Cut.concat u w)
  have hy : hits y (Cut.concat u w) := h ▸ Cut.seam x v
  cases Complement.unique anti hy (show hits t _ from Cut.seam u w)
  have hc : (⟨Cut.concat x v,Cut.seam x v⟩ : {s : Chain l r // y.val ∈ s.val}) =
      ⟨Cut.concat u w,Cut.seam u w⟩ := Subtype.ext h
  have ha := congrArg (fun s : {s : Chain l r // y.val ∈ s.val} =>
    Cut.lower s.val s.property) hc
  have hb := congrArg (fun s : {s : Chain l r // y.val ∈ s.val} =>
    Cut.upper s.val s.property) hc
  simp only [Cut.low_concat] at ha
  simp only [Cut.high_concat] at hb
  rw [ha,hb]

theorem range_iff (x : Chain l r) :
    x ∈ Set.range (join (l := l) (z := z) (r := r)) ↔
      ∃ y : Complement l z r, hits y x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.1,Cut.seam i.2.1 i.2.2⟩
  rintro ⟨y,h⟩
  exact ⟨⟨y,Cut.lower x h,Cut.upper x h⟩,Cut.recover x h⟩

variable [Fintype D]

def matching (hl : l ≤ z) (hr : z ≤ r)
    (anti : ∀ y t : Complement l z r, y.val ≤ t.val → y = t) : Rule l r :=
  Complement.glue hl hr anti (fun y => idle l y.val) (fun y => idle y.val r)

theorem hit_iff (x : Chain l r) :
    (matching hl hr anti).point x = none ↔ ∃ y : Complement l z r, hits y x := by
  constructor
  · exact Complement.contains hl hr anti _ _ x
  rintro ⟨y,hy⟩
  exact (Complement.critical hl hr anti _ _ _ hy).mpr ⟨rfl,rfl⟩

theorem listing : Listing (matching hl hr anti) (join (z := z)) where
  inj := injective anti
  covered x := (range_iff x).trans (hit_iff hl hr anti x).symm
  up := by
    intro i j hi hij
    obtain ⟨y,hy⟩ := (hit_iff hl hr anti i).mp hi
    exact (hit_iff hl hr anti j).mpr ⟨y,hij hy⟩

omit [Fintype D] in
include anti in
theorem off (i j : Pair l z r) (hne : i.1 ≠ j.1) :
    coefficient (join i) (join j) = 0 := by
  by_contra h
  exact hne (Complement.unique anti (x := join j)
    (show hits i.1 (join j) from (nonzero h).sub (Cut.seam i.2.1 i.2.2))
    (show hits j.1 (join j) from Cut.seam j.2.1 j.2.2))

end Flags.Integral.Split

end LieVertices

end
end CommutingLifts
