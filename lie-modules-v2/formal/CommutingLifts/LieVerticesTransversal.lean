module
public import CommutingLifts.LieVerticesInvariant

/-!
# All complements of the orbit partition are transversals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential MulAction

namespace Flags
namespace Partition

variable {G X : Type} [Group G] [MulAction G X]

open scoped Symmetry

variable {P : Subgroup G}

abbrev Sections (P : Subgroup G) (X : Type) [MulAction G X] :=
  Complement ⊥ (orbitPart P X) ⊤

variable (y : Sections P X)

theorem transitive (a i : X) : ∃ g : P, y.val.val (g • a) i := by
  have ht := (joined y.val).symm.trans y.property.1
  have : (spread y.val).val = ⊤ := congrArg Subtype.val ht
  exact Setoid.eq_top_iff.mp this a i

theorem thin {i j : X} (h : y.val.val i j) (ht : orbitRel P X i j) : i = j := by
  have e : (y.val ⊓ orbitPart P X).val i j := ⟨h,ht⟩
  rw [y.property.2] at e
  exact e

theorem fixed (g : P) (i : X) : y.val.val (g • i) i ↔ g • i = i :=
  ⟨fun h => thin y h (adjacent g i),fun h => by rw [h]⟩

theorem transverse_anti (t : Sections P X) (h : y.val ≤ t.val) : y = t := by
  apply Subtype.ext
  apply le_antisymm h
  intro i j ht
  obtain ⟨g,hg⟩ := transitive y i j
  have eq := (fixed t g i).mp (t.val.val.trans (h hg) (t.val.val.symm ht))
  rwa [eq] at hg

abbrev Index (P : Subgroup G) (X : Type) [MulAction G X] := Quotient (orbitRel P X)

def label (P : Subgroup G) (x : X) : Index P X := Quotient.mk _ x

theorem label_iff (i j : X) : label P i = label P j ↔ orbitRel P X i j :=
  Quotient.eq

@[simp]
theorem label_move (g : P) (i : X) : label P (g • i) = label P i :=
  (label_iff _ _).mpr (adjacent g i)

def below (s : Setoid (Index P X)) : Inv P X :=
  pack (y.val.val ⊓ Setoid.comap (label P) s)
    (fun g i j h => ⟨move y.val g h.1,by
      change s (label P (g • i)) (label P (g • j))
      rw [label_move,label_move]
      exact h.2⟩)

theorem below_le (s t : Setoid (Index P X)) : below y s ≤ below y t ↔ s ≤ t := by
  constructor
  · intro h i j
    induction i using Quotient.inductionOn with | _ i =>
    induction j using Quotient.inductionOn with | _ j =>
    intro e
    obtain ⟨g,hg⟩ := transitive y i j
    have k : s (label P (g • i)) (label P j) := by rw [label_move]; exact e
    have w : t (label P (g • i)) (label P j) := (h (x := g • i) (y := j) ⟨hg,k⟩).2
    rwa [label_move] at w
  · exact fun h _ _ k => ⟨k.1,h k.2⟩

def lower : Setoid (Index P X) ↪o Inv P X where
  toFun := below y
  inj' := by
    intro s t he
    exact le_antisymm ((below_le y s t).mp he.le) ((below_le y t s).mp he.ge)
  map_rel_iff' := below_le y _ _

theorem minimum : lower y ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  exact fun i j h => thin y h.1 ((label_iff i j).mp h.2)

theorem maximum : lower y ⊤ = y.val :=
  le_antisymm (fun _ _ h => h.1) (fun _ _ h => ⟨h,True.intro⟩)

theorem full (s : Inv P X) (_ : ⊥ ≤ s) (hs : s ≤ y.val) : ∃ t, lower y t = s := by
  have ho : Function.Surjective (label (X := X) P) := Quotient.mk_surjective
  have hl : Setoid.ker (label P) ≤ (spread s).val := by
    intro i j he
    have le : orbitPart P X ≤ spread s := (joined s) ▸ le_sup_right
    exact le ((label_iff i j).mp he)
  obtain ⟨t,ht⟩ := image _ ho _ hl
  refine ⟨t,le_antisymm ?_ ?_⟩
  · rintro i j ⟨hy,h⟩
    change pull _ ho t i j at h
    rw [ht] at h
    obtain ⟨g,hg⟩ := h
    have eq := (fixed y g i).mp (y.val.val.trans (hs hg) (y.val.val.symm hy))
    rwa [eq] at hg
  · intro i j h
    refine ⟨hs h,?_⟩
    change pull _ ho t i j
    rw [ht]
    exact ⟨1,by simpa using h⟩

end Partition
end Flags

end LieVertices

end
end CommutingLifts
