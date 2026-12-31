module

public import CommutingLifts.LieVerticesGridAffineRestrictions
public import CommutingLifts.LieVerticesGridAffineRight

/-!
# Normalizer cosets and the section index
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

theorem section_eq_iff (g h : NormGroup P) :
    permute P X g B.slice = permute P X h B.slice ↔
      g⁻¹ * h ∈ B.H.subgroupOf (NormGroup P) := by
  rw [Subgroup.mem_subgroupOf,B.mem_H,map_mul,map_inv,Perm.mul_apply]
  change _ ↔ (permute P X g).symm (permute P X h B.slice) = B.slice
  rw [Equiv.symm_apply_eq,eq_comm]

/-- The map on left cosets in the normalizer. -/
def sectionAt : (NormGroup P ⧸ B.H.subgroupOf (NormGroup P)) → Sections P X :=
  Quotient.lift (fun g : NormGroup P => permute P X g B.slice)
    (fun g h he => (B.section_eq_iff g h).mpr (QuotientGroup.leftRel_apply.mp he))

theorem sectionAt_mk (g : NormGroup P) : B.sectionAt g = permute P X g B.slice := rfl

theorem sectionAt_injective : Function.Injective B.sectionAt := by
  intro i j
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective j
  rw [B.sectionAt_mk,B.sectionAt_mk,B.section_eq_iff,QuotientGroup.eq]
  exact id

variable (s : Supported P X p) (a : X)

include s a in
theorem sectionAt_surjective : Function.Surjective B.sectionAt := by
  intro y
  obtain ⟨C,rfl⟩ := represents s a y
  exact ⟨QuotientGroup.mk (B.lift C 1 1),B.slices C 1 1⟩

def sectionCosets (s : Supported P X p) (a : X) :
    (NormGroup P ⧸ B.H.subgroupOf (NormGroup P)) ≃ Sections P X :=
  Equiv.ofBijective B.sectionAt ⟨B.sectionAt_injective,B.sectionAt_surjective s a⟩

theorem sectionCosets_mk (g : NormGroup P) :
    B.sectionCosets s a g = permute P X g B.slice := rfl

include s a in
theorem index_H : (B.H.subgroupOf (NormGroup P)).index = Nat.card (Sections P X) :=
  (Subgroup.index_eq_card _).trans (Nat.card_congr (B.sectionCosets s a))

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
