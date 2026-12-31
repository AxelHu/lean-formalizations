module

public import CommutingLifts.LieVerticesInducedCornerTransport

/-!
# An equivariant map to induction of the tensor product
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

variable [Fintype D] [DecidableEq D]

/-- Sum the transported values against the images of the delta functions. -/
def assemble (f : indSpace K P S) (g : G) : S ⊗[K] T :=
  ∑ d, A.transport f g (A.l d) ⊗ₜ[K] A.atom d

theorem assemble_add (f f' : indSpace K P S) (g : G) :
    A.assemble (f + f') g = A.assemble f g + A.assemble f' g := by
  simp only [assemble, transport, Submodule.coe_add, Pi.add_apply, map_add,
    TensorProduct.add_tmul, Finset.sum_add_distrib]

theorem assemble_smul (r : K) (f : indSpace K P S) (g : G) :
    A.assemble (r • f) g = r • A.assemble f g := by
  simp only [assemble, transport, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul,
    ← TensorProduct.smul_tmul', Finset.smul_sum]

theorem assemble_move (f : indSpace K P S) (g : G) (h : H) :
    A.tensorRep h (A.assemble f (g * h.val)) = A.assemble f g := by
  rw [assemble, map_sum, assemble]
  simp only [A.tensorRep_pure, A.transport_move, A.atom_move]
  exact Equiv.sum_comp (Equiv.mulLeft (A.π h))
    (fun d => A.transport f g (A.l d) ⊗ₜ[K] A.atom d)

theorem assemble_mul (f : indSpace K P S) (g : G) (h : H) :
    A.assemble f (g * h.val) = A.tensorRep h⁻¹ (A.assemble f g) := by
  rw [← A.assemble_move f g h, A.tensor_cancel]

/-- The surjection from induction at P to induction at H. -/
def descend : indSpace K P S →ₗ[K] indSpace K H A.tensorRep.asModule where
  toFun f := ⟨fun g => A.tensorRep.asModuleEquiv.symm (A.assemble f g), by
    intro g h
    dsimp only
    rw [A.assemble_mul, Representation.asModuleEquiv_symm_map_rho]⟩
  map_add' f f' := by
    apply Subtype.ext
    funext g
    change A.tensorRep.asModuleEquiv.symm (A.assemble (f + f') g) =
      A.tensorRep.asModuleEquiv.symm (A.assemble f g) +
        A.tensorRep.asModuleEquiv.symm (A.assemble f' g)
    rw [A.assemble_add, map_add]
  map_smul' r f := by
    apply Subtype.ext
    funext g
    change A.tensorRep.asModuleEquiv.symm (A.assemble (r • f) g) =
      r • A.tensorRep.asModuleEquiv.symm (A.assemble f g)
    rw [A.assemble_smul, map_smul]

theorem value_descend (f : indSpace K P S) (g : G) :
    A.value (A.descend f) g = A.assemble f g :=
  A.tensorRep.asModuleEquiv.apply_symm_apply _

theorem descend_shift (z : G) (f : indSpace K P S) :
    A.descend (shift z f) = shift z (A.descend f) := by
  apply Subtype.ext
  funext g
  apply A.tensorRep.asModuleEquiv.injective
  change A.value (A.descend (shift z f)) g = A.value (A.descend f) (z⁻¹ * g)
  simp only [A.value_descend, assemble, A.transport_shift]

end Data

end
end CommutingLifts.LieVertices.InducedCorner
