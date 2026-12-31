module
public import CommutingLifts.LieVerticesGreenSingles

/-!
# The two uniqueness assertions as module statements.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual MulAction
namespace Green

variable {K G M U V : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V]


variable [Fintype G] (P : Subgroup G)
    {W : Type} [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K (N P)) W]
    [IsScalarTower K (MonoidAlgebra K (N P)) W]

structure Outcome (K : Type) [Field K] (P : Subgroup G) (U W V : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup W] [Module K W] [Module (MonoidAlgebra K (N P)) W]
    [IsScalarTower K (MonoidAlgebra K (N P)) W]
    [AddCommGroup V] [Module K V] [Module (MonoidAlgebra K G) V]
    [IsScalarTower K (MonoidAlgebra K G) V] : Prop where
  summand : Indecomposable (MonoidAlgebra K G) U
  vertex : Vertex K P U
  induced : Indecomposable (MonoidAlgebra K (N P)) W
  localVertex : Vertex K (E P) W
  restriction : Once K (E P) (Restriction.restrict K (N P) U) W
  induction : Once K P V U

variable [FiniteDimensional K M] (r : Retract (MonoidAlgebra K G) M U)
    (s : Retract (MonoidAlgebra K G) M V)
    (t : Retract (MonoidAlgebra K (N P)) (Restriction.restrict K (N P) M) W)

local notation "c₀" => Restriction.canonical K (N P) M
def changeAmbient (K : Type) [Field K] (H : Subgroup G) (M : Type)
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] :=
  fixedTransport H (Restriction.canonical K H M).iso.conjRingEquiv
    (Restriction.canonical K H M).end_action

local notation "Φ" => changeAmbient K (N P) M

theorem outcome (h : Pair P r.projector (Φ t.projector) s.projector) :
    Outcome K P U W V := by
  let : StablePowers (End K M) := StablePowers.finite_dimension K _
  let : FiniteDimensional K (Restriction.restrict K (N P) M) :=
    Module.Finite.equiv (c₀).iso.symm
  let : StablePowers (End K (Restriction.restrict K (N P) M)) := StablePowers.finite_dimension K _
  have hi := r.projector_primitive.mp h.primitive_G
  have hp : Primitive t.projector := by
    have a := primitive_map (Φ).symm h.primitive_N
    rwa [(Φ).symm_apply_apply] at a
  have hj := t.projector_primitive.mp hp
  have ht := (send_vertex _ _ (c₀).end_action _ _ hp).mp h.vertex_N
  refine ⟨hi,(r.vertex hi P).mpr h.vertex_G,hj,(t.vertex hj (E P)).mpr ht,?_,?_⟩
  · let b := Restriction.canonical K (N P) U
    apply singles_once ((c₀).take b r) (E P) t
    apply pull_singles (N P) _ (c₀).end_action
    rw [take_projection]
    intro ι f d
    obtain ⟨i,hi,_,h'⟩ := h.restricts d
    exact ⟨i,hi,h'⟩
  · apply singles_once s P r
    intro ι f d
    obtain ⟨i,hi,_,h'⟩ := h.induces d
    exact ⟨i,hi,h'⟩

end Green

end LieVertices

end
end CommutingLifts
