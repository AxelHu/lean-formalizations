module
public import CommutingLifts.LieVerticesGreenOrbit

/-!
# A multiplicity-one assertion for every choice of conjugate vertex.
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


variable [Fintype G] {P Q : Subgroup G}

theorem same_relative (e : U ≃ₗ[MonoidAlgebra K G] V) (P : Subgroup G) :
    Relative K P U ↔ Relative K P V := by
  let r : Retract (MonoidAlgebra K G) U V := ⟨e.symm.toLinearMap,e.toLinearMap,e.apply_symm_apply⟩
  have hr : r.projector = 1 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  rw [r.relative P,hr,relative_iff]

theorem same_vertex (e : U ≃ₗ[MonoidAlgebra K G] V) (P : Subgroup G) :
    Vertex K P U ↔ Vertex K P V :=
  and_congr (same_relative e P) (forall_congr' fun Q => imp_congr_right fun _ =>
    not_congr (same_relative e Q))

variable [FiniteDimensional K U]

theorem exactly (h : Once K P U V) {ι : Type} [Fintype ι] (d : Parts K G U ι) :
    ∃ i, (∀ k, Nonempty (d.summand k ≃ₗ[MonoidAlgebra K G] V) ↔ k = i) ∧
      (∀ k Q, Vertex K Q (d.summand k) → (Counting.Conjugate P Q ↔ k = i)) ∧
      (∀ k Q, Counting.Conjugate P Q → (Vertex K Q (d.summand k) ↔ k = i)) := by
  obtain ⟨i,⟨e⟩,hi⟩ := h d
  have hv := (same_vertex e P).mp ((hi i).mpr rfl)
  have hl (k : ι) : FiniteDimensional K (d.summand k) :=
    Module.Finite.of_injective ((d.summand k).subtype.restrictScalars K)
      (Submodule.injective_subtype _)
  refine ⟨i,fun k => ⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨f⟩
    exact (hi k).mp ((same_vertex f P).mpr hv)
  · rintro rfl
    exact ⟨e⟩
  · intro k Q hq
    let := hl k
    rw [← hi k,vertex_orbit (d.indecomp k) hq]
    exact ⟨Counting.Conjugate.symm,Counting.Conjugate.symm⟩
  · intro k Q hq
    let := hl k
    rw [← hi k]
    exact ⟨fun hv => (vertex_orbit (d.indecomp k) hv).mpr hq.symm,
      fun hv => (vertex_orbit (d.indecomp k) hv).mpr hq⟩

end Green

end LieVertices

end
end CommutingLifts
