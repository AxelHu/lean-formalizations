module
public import CommutingLifts.LieVerticesGreenSwitch

/-!
# One occurrence of a specified vertex and its actual module.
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

variable (r : Retract (MonoidAlgebra K G) M U)
    {ι : Type} [Fintype ι] (d : Parts K G U ι)

def Once (K : Type) [Field K] [Fintype G] (P : Subgroup G) (U V : Type)
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U] [IsScalarTower K (MonoidAlgebra K G) U]
    [AddCommGroup V] [Module (MonoidAlgebra K G) V] : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : Parts K G U ι), ∃ i,
    Nonempty (d.summand i ≃ₗ[MonoidAlgebra K G] V) ∧
      ∀ k, Vertex K P (d.summand k) ↔ k = i

def Singles {A : Type} [Ring A] [MulSemiringAction G A] [Fintype G]
    (P : Subgroup G) (x y : invariantRing G A) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : Decomposition x ι), ∃ i,
    Same (a.p i) y ∧ ∀ k, AtVertex P (a.p k) ↔ k = i

variable [Fintype G] [StablePowers (End K M)] (P : Subgroup G)
    (s : Retract (MonoidAlgebra K G) M V)

omit [Module K V] [IsScalarTower K (MonoidAlgebra K G) V] in
theorem singles_once (h : Singles P r.projector s.projector) : Once K P U V := by
  intro ι f d
  obtain ⟨i,hi,hk⟩ := h (enlarge r d)
  exact ⟨i, ((r.comp (d.summandRet i)).projector_same s).mp hi,fun k =>
    ((r.comp (d.summandRet k)).vertex (d.indecomp k) P).trans (hk k)⟩

end Green

end LieVertices

end
end CommutingLifts
