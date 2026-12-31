module

public import CommutingLifts.LieVerticesInducedCornerAssemble

/-!
# The equivariant section by contraction at the identity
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

/-- Restrict the covariance condition to P and contract the tensor at the identity of D. -/
def embed : indSpace K H A.tensorRep.asModule →ₗ[K] indSpace K P S where
  toFun F := ⟨fun g => A.contract 1 (A.value F g), by
    intro g p
    change A.contract 1 (A.value F (g * (Subgroup.inclusion A.le p).val)) =
      MonoidAlgebra.of K P p⁻¹ • A.contract 1 (A.value F g)
    rw [A.value_mul, ← map_inv (Subgroup.inclusion A.le), A.contract_inclusion]⟩
  map_add' F F' := by
    apply Subtype.ext
    funext g
    change A.contract 1 (A.value (F + F') g) =
      A.contract 1 (A.value F g) + A.contract 1 (A.value F' g)
    simp only [value, Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' r F := by
    apply Subtype.ext
    funext g
    change A.contract 1 (A.value (r • F) g) = r • A.contract 1 (A.value F g)
    simp only [value, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul]

theorem embed_apply (F : indSpace K H A.tensorRep.asModule) (g : G) :
    (A.embed F).val g = A.contract 1 (A.value F g) := rfl

theorem embed_shift (z : G) (F : indSpace K H A.tensorRep.asModule) :
    A.embed (shift z F) = shift z (A.embed F) := by
  apply Subtype.ext
  funext g
  exact A.embed_apply F (z⁻¹ * g)

theorem transport_embed (F : indSpace K H A.tensorRep.asModule) (g : G) (d : D) :
    A.transport (A.embed F) g (A.l d) = A.contract d (A.value F g) := by
  rw [transport, A.embed_apply, A.value_mul, A.contract_lift]

variable [Fintype D] [DecidableEq D]

theorem descend_embed (F : indSpace K H A.tensorRep.asModule) :
    A.descend (A.embed F) = F := by
  apply Subtype.ext
  funext g
  apply A.tensorRep.asModuleEquiv.injective
  change A.value (A.descend (A.embed F)) g = A.value F g
  simp only [A.value_descend, assemble, A.transport_embed, A.tensor_resolve]

theorem embed_injective : Function.Injective A.embed := by
  intro F F' h
  exact (A.descend_embed F).symm.trans ((congrArg A.descend h).trans (A.descend_embed F'))

theorem descend_surjective : Function.Surjective A.descend :=
  fun F => ⟨A.embed F, A.descend_embed F⟩

end Data

end
end CommutingLifts.LieVertices.InducedCorner
