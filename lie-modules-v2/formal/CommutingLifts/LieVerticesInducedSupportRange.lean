module

public import CommutingLifts.LieVerticesInducedSupportMaps

/-!
# The actual N-equivariant equivalence on the supported image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)
    {N : Subgroup G} (h : H ≤ N)

/-- Tensor coordinates for a function induced within N. -/
def localValue (F : A.localSpace h) (x : N) : S ⊗[K] T :=
  (A.localRep h).asModuleEquiv (F.val x)

theorem localValue_mul (F : A.localSpace h) (x : N) (u : H.subgroupOf N) :
    A.localValue h F (x * u.val) =
      A.tensorRep (Subgroup.subgroupOfEquivOfLe h u)⁻¹ (A.localValue h F x) := by
  change A.localValue h F (x * u.val) = A.localRep h u⁻¹ (A.localValue h F x)
  apply (A.localRep h).asModuleEquiv.symm.injective
  rw [Representation.asModuleEquiv_symm_map_rho]
  simp only [localValue, LinearEquiv.symm_apply_apply]
  exact F.property x u

variable [Fintype D] [DecidableEq D]

theorem shift_mem_local_range (z : N) {f : indSpace K P S} (hf : f ∈ (A.localProj h).range) :
    shift z.val f ∈ (A.localProj h).range := by
  rw [A.mem_local_range_iff, A.localProj_shift, (A.mem_local_range_iff h).mp hf]

def localShift (z : N) (f : (A.localProj h).range) : (A.localProj h).range :=
  ⟨shift z.val f.val, A.shift_mem_local_range h z f.property⟩

theorem localShift_val (z : N) (f : (A.localProj h).range) :
    (A.localShift h z f).val = shift z.val f.val := rfl

/-- Descent followed by restriction identifies the supported image with induction inside N. -/
def localRangeEquiv : (A.localProj h).range ≃ₗ[K] A.localSpace h where
  toFun f := A.localDown h f.val
  invFun F := ⟨A.localUp h F, (A.mem_local_range_iff h).mpr (A.localProj_localUp h F)⟩
  left_inv f := Subtype.ext
    ((A.localUp_localDown h f.val).trans ((A.mem_local_range_iff h).mp f.property))
  right_inv F := A.localDown_localUp h F
  map_add' f f' := map_add (A.localDown h) f.val f'.val
  map_smul' c f := map_smul (A.localDown h) c f.val

theorem localRangeEquiv_apply (f : (A.localProj h).range) :
    A.localRangeEquiv h f = A.localDown h f.val := rfl

theorem localRangeEquiv_symm_apply (F : A.localSpace h) :
    ((A.localRangeEquiv h).symm F).val = A.localUp h F := rfl

theorem localRangeEquiv_shift (z : N) (f : (A.localProj h).range) :
    A.localRangeEquiv h (A.localShift h z f) = shift z (A.localRangeEquiv h f) :=
  A.localDown_shift h z f.val

theorem localRangeEquiv_symm_shift (z : N) (F : A.localSpace h) :
    (A.localRangeEquiv h).symm (shift z F) = A.localShift h z ((A.localRangeEquiv h).symm F) :=
  Subtype.ext (A.localUp_shift h z F)

theorem localRangeEquiv_value (f : (A.localProj h).range) (x : N) :
    A.localValue h (A.localRangeEquiv h f) x = A.assemble f.val x.val := by
  change (A.localRep h).asModuleEquiv
    (pullEquiv h A.tensorRep ((A.descend f.val).val x.val)) = _
  rw [pullEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact A.value_descend f.val x.val

end Data

end
end CommutingLifts.LieVertices.InducedCorner
