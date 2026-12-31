module

public import CommutingLifts.LieVerticesTraceRankDelta

/-!
# A lower bound for norm rank inside an actual orthogonal decomposition
-/

@[expose] public section

namespace CommutingLifts.LieVertices.TraceRank
noncomputable section

open Finset Module Dynkin Norms
open scoped Classical

open Actual MonoidAlgebra

abbrev acting (K G M : Type) [Field K] [Group G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] :
    Representation K G M := act K G M

variable {K G M ι β : Type} [Field K] [Group G] [Fintype G] [AddCommGroup M]
    [Module K M] [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [Fintype ι] [Fintype β] (d : Parts K G M ι)

theorem parts_rank [FiniteDimensional K M] (i : β ↪ ι)
    (h : ∀ j, ∃ x : d.summand (i j), (∑ g : G, of K G g • x) ≠ 0) :
    Fintype.card β ≤ finrank K (LinearMap.range (acting K G M).norm) := by
  choose x hx using h
  let y (j : β) := ∑ g : G, of K G g • x j
  have hy (j : β) : (y j).val ∈ LinearMap.range (acting K G M).norm := by
    refine ⟨(x j).val,?_⟩
    rw [norm_apply]
    change _ = (d.summand (i j)).subtype (∑ g : G, of K G g • x j)
    rw [map_sum]
    rfl
  let w (j : β) : LinearMap.range (acting K G M).norm := ⟨(y j).val,hy j⟩
  suffices LinearIndependent K w from this.fintype_card_le_finrank
  apply LinearIndependent.of_comp (LinearMap.range (acting K G M).norm).subtype
  apply independent_of_images (fun j => (d.p (i j)).val)
  · exact fun j => congrArg Subtype.val (d.prim (i j)).idem.eq
  · exact fun j k hjk => congrArg Subtype.val
      (d.orthogonal _ _ (fun h => hjk (i.injective h)))
  · exact fun j h => hx j (Subtype.ext h)
  · exact fun j => (y j).property

end
end CommutingLifts.LieVertices.TraceRank
