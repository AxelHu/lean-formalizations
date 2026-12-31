module

public import CommutingLifts.LieVerticesGridAffineLift

/-!
# The stabilizer modulo translations in the Weyl group
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
noncomputable section

open MulAction Actual Equiv
open scoped Classical

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} (B : Grid P X)

variable (s : Supported P X p) (a : X)

include s in
theorem inc_injective : Function.Injective B.inc := by
  intro d e he
  apply Prod.ext
  · exact (B.linear_inc s d).symm.trans ((congrArg (linear s) he).trans (B.linear_inc s e))
  · exact (B.slots_inc d).symm.trans ((congrArg (onSlots P) he).trans (B.slots_inc e))

include s a in
/-- Modulo P every element preserving the slice has its canonical lift
as representative. This identifies the actual two maps out of H. -/
theorem quotient_eq_inc (h : B.H) : toWeyl P (B.ι h) = B.inc (B.π h) := by
  apply B.injective s a
  unfold triple
  rw [sections_mk,B.preserves,linear_mk,slots_mk,B.sections_inc,B.linear_inc,B.slots_inc]
  rfl

include s a in
theorem π_eq_one (h : B.H) : B.π h = 1 ↔ h.val ∈ P := by
  have e : toWeyl P (B.ι h) = 1 ↔ h.val ∈ P :=
    (QuotientGroup.eq_one_iff (B.ι h)).trans Subgroup.mem_subgroupOf
  rw [← e,B.quotient_eq_inc s a,← map_one B.inc]
  exact (B.inc_injective s).eq_iff.symm

include s a in
theorem ker_π : B.π.ker = P.subgroupOf B.H := by
  ext h
  rw [MonoidHom.mem_ker,B.π_eq_one s a,Subgroup.mem_subgroupOf]

include s a in
theorem π_left (u : P) : B.π (Subgroup.inclusion B.le_H u) = 1 :=
  (B.π_eq_one s a _).mpr u.property

end
end CommutingLifts.LieVertices.Flags.Partition.Normal.Grid
