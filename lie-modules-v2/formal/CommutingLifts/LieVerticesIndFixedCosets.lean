module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# Kernel representatives for a subgroup mapping onto the quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

variable {G T : Type} [Group G] [Group T]
    (φ : G →* T) (S : Subgroup G) (hs : Function.Surjective (φ.comp S.subtype))

/-- Correct a left coset representative on the right so it belongs to the kernel. -/
def kernelRep (q : G ⧸ S) : φ.ker :=
  let s := lift (φ.comp S.subtype) hs (φ (rep q))
  ⟨rep q * s.val⁻¹, by
    have h : φ s.val = φ (rep q) := lift_eq (φ.comp S.subtype) hs _
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]⟩

@[simp] theorem kernelRep_mk (q : G ⧸ S) :
    ((kernelRep φ S hs q).val : G ⧸ S) = q := by
  let s := lift (φ.comp S.subtype) hs (φ (rep q))
  exact (QuotientGroup.mk_mul_of_mem (rep q) (S.inv_mem s.property)).trans (rep_mk q)

/-- No finiteness or normality assumption on the subgroup is required. -/
def kernelCosets : (φ.ker ⧸ S.subgroupOf φ.ker) ≃ (G ⧸ S) where
  toFun q := ((rep q).val : G ⧸ S)
  invFun q := (kernelRep φ S hs q : φ.ker ⧸ S.subgroupOf φ.ker)
  left_inv q := by
    refine Eq.trans ?_ (rep_mk q)
    apply QuotientGroup.eq.mpr
    apply Subgroup.mem_subgroupOf.mpr
    exact QuotientGroup.eq.mp (kernelRep_mk φ S hs ((rep q).val : G ⧸ S))
  right_inv q := by
    refine Eq.trans ?_ (kernelRep_mk φ S hs q)
    apply QuotientGroup.eq.mpr
    exact Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp
      (rep_mk (kernelRep φ S hs q : φ.ker ⧸ S.subgroupOf φ.ker)))

include hs in
theorem index_eq : S.relIndex φ.ker = S.index :=
  Nat.card_congr (kernelCosets φ S hs)

end
end CommutingLifts.LieVertices.IndFixed
