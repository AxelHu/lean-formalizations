module

public import CommutingLifts.LieVerticesGridCoordinates

/-!
# The stabilizer of a grid section inside the permutation group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

abbrev D (P : Subgroup (Perm X)) := MulAut P × Perm (Index P X)

/-- Work inside the original permutation group, retaining both the
normalizing condition and preservation of the distinguished section. -/
def H : Subgroup (Perm X) :=
  ((stabilizer (Perm (Sections P X)) B.slice).comap (permute P X)).map
    (NormGroup P).subtype

theorem H_le : B.H ≤ NormGroup P := Subgroup.map_subtype_le _

theorem mem_H (g : NormGroup P) :
    g.val ∈ B.H ↔ permute P X g B.slice = B.slice := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := Subgroup.mem_map.mp h
    have e : r = g := Subtype.ext he
    subst r
    exact hr
  · intro h
    exact Subgroup.mem_map.mpr ⟨g,h,rfl⟩

theorem le_H : P ≤ B.H := by
  intro g hg
  let r : NormGroup P := ⟨g,Subgroup.le_normalizer hg⟩
  apply (B.mem_H r).mpr
  have he : permute P X r = 1 :=
    MonoidHom.mem_ker.mp (trivialSlice (Subgroup.mem_subgroupOf.mpr hg))
  rw [he,Perm.one_apply]

/-- Inclusion into the normalizer. -/
abbrev ι : B.H →* NormGroup P := Subgroup.inclusion B.H_le

theorem preserves (h : B.H) : permute P X (B.ι h) B.slice = B.slice :=
  (B.mem_H (B.ι h)).mp h.property

/-- The linear part on the group and the permutation of the orbit labels. -/
def π : B.H →* D P :=
  (P.normalizerMonoidHom.prod (slots P X)).comp B.ι

theorem π_fst (h : B.H) : (B.π h).1 = P.normalizerMonoidHom (B.ι h) := rfl

theorem π_snd (h : B.H) : (B.π h).2 = slots P X (B.ι h) := rfl

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
