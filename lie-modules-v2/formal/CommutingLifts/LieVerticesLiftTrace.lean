module
public import CommutingLifts.LieVerticesReflectSlice
public import CommutingLifts.LieVerticesIsolate
public import CommutingLifts.LieVerticesStageTrace

/-!
# The trace ideal passes in both directions through a regular slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular
namespace Slice

variable {G H K Z Y : Type} [Group G] [Group H] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    [Fintype G]

variable (D : Slice K G H Y Z)
local notation "L" => Slice.toLayer D
local notation "U" => Layer.U (Slice.toLayer D)

local notation "E" => invariantRing G (End K Y)
local notation "J" => invariantRing H (End K Z)

variable [Fintype H]

theorem down_trace (b : E) (hb : Traced ⊥ b) : Traced ⊥ (D.reduce b) := by
  obtain ⟨v,hv⟩ := (from_trivial b).mp hb
  obtain ⟨f,hf⟩ := Layer.inc_norm L v
  apply (from_trivial _).mpr
  refine ⟨D.compress f,?_⟩
  simp only [← D.compress_inc,← map_sum D.compress,hf,hv]
  rfl

theorem up_trace (unit : ((Layer.stage L).index : K) ≠ 0) (hs : D.Spreads)
    (f : J) (hf : Traced ⊥ f) :
    ∃ b : E, D.reduce b = f ∧ Traced ⊥ b := by
  obtain ⟨b,hb⟩ := hs f
  refine ⟨b,D.entry_determine f b hb,?_⟩
  obtain ⟨v,hv⟩ := (from_trivial f).mp hf
  apply ascent (Layer.stage L) unit b (D.isolate v)
  rw [Layer.sum_stage L]
  simp only [← D.isolate_inc,← map_sum D.isolate,hv]
  exact D.isolate_total f b hb

end Slice
end Regular

end LieVertices

end
end CommutingLifts
