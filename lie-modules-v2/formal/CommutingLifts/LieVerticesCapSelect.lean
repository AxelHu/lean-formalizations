module
public import CommutingLifts.LieVerticesCapRestrict

/-!
# Transport a source projector without changing the transfer witness
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction MulAction Actual

namespace Actual.Restriction
variable {K G U V A B : Type} [Field K] [Group G] {P : Subgroup G}
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]
    [AddCommGroup A] [Module K A] [Module (MonoidAlgebra K P) A]
    [IsScalarTower K (MonoidAlgebra K P) A]
    [AddCommGroup B] [Module K B] [Module (MonoidAlgebra K P) B]
    [IsScalarTower K (MonoidAlgebra K P) B]

variable {S : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
  [IsScalarTower K (MonoidAlgebra K P) S]

omit [Module K B] [IsScalarTower K (MonoidAlgebra K P) B]
    [Module K S] [IsScalarTower K (MonoidAlgebra K P) S] in
theorem same_image (r : Retract (MonoidAlgebra K P) A B) (e : B ≃ₗ[MonoidAlgebra K P] S) :
    (r.comp (Source.usingIso e.symm)).projector = r.projector := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change r.i (e.symm (e (r.r x))) = r.i (r.r x)
  rw [LinearEquiv.symm_apply_apply]

theorem named [Fintype G] [Fintype P] [FiniteDimensional K U] [FiniteDimensional K A]
    (c : Restriction K P U A)
    (identify : ∀ W : Submodule (MonoidAlgebra K P) A,
      Retract (MonoidAlgebra K P) A W →
      Indecomposable (MonoidAlgebra K P) W → Vertex K (⊤ : Subgroup P) W →
      Nonempty (W ≃ₗ[MonoidAlgebra K P] S))
    (hu : Indecomposable (MonoidAlgebra K G) U) (hv : Vertex K P U) :
    Nonempty (Retract (MonoidAlgebra K P) A S) ∧ InInduction K P U S := by
  let : StablePowers (Module.End K U) := StablePowers.finite_dimension K _
  let : StablePowers (Module.End K A) := StablePowers.finite_dimension K _
  let r : Retract (MonoidAlgebra K G) U U := ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩
  have hi : Primitive (1 : invariantRing G (Module.End K U)) := r.projector_primitive.mpr hu
  have ht : AtVertex P (1 : invariantRing G (Module.End K U)) := (r.vertex hu P).mp hv
  obtain ⟨ι,iι,⟨d⟩⟩ := exists_parts (K := K) (G := P) (M := A)
  obtain ⟨j,hj,u,he⟩ := select_source c.iso.conjRingEquiv c.end_action hi ht d
  obtain ⟨e⟩ := identify (d.summand j) (d.summandRet j) (d.indecomp j)
    ((d.vertex_iff ⊤ j).mpr hj)
  let t := (d.summandRet j).comp (Source.usingIso e.symm)
  refine ⟨⟨t⟩,c.induces t u ?_⟩
  rw [show t.projector = (d.summandRet j).projector from same_image _ e]
  exact he

end Actual.Restriction

end LieVertices

end
end CommutingLifts
