module
public import CommutingLifts.LieVerticesLiftTrace
public import CommutingLifts.LieVerticesSmallTrace

/-!
# Primitive projectors, equivalence of summands and projectivity descend simultaneously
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

variable {p : ℕ} [Fact p.Prime] [CharP K p] (hp : IsPGroup p (D.toLayer.U))
    (hs : D.Spreads) [StablePowers (End K Y)] {e f : invariantRing G (End K Y)}

include hp hs
theorem primitive (he : Primitive e) : Primitive (D.reduce e) :=
  he.image D.reduce (fun hz => he.nonzero (D.reflects hp he.idem hz))
    (fun y _ => D.surjective hs y)

theorem same_iff (he : Primitive e) (hf : Primitive f) :
    Same (D.reduce e) (D.reduce f) ↔ Same e f := by
  exact ⟨he.lift_same hf D.reduce (D.primitive hp hs he).nonzero
    (D.primitive hp hs hf).nonzero (fun _ => D.surjective hs _)
    (fun _ => D.surjective hs _), fun h => h.map D.reduce⟩

variable [Fintype H] (unit : (D.toLayer.stage.index : K) ≠ 0)
include unit
theorem trace_iff (he : Primitive e) :
    Traced ⊥ (D.reduce e) ↔ Traced ⊥ e := by
  refine ⟨fun ht => ?_, D.down_trace e⟩
  obtain ⟨b,hb,htr⟩ := D.up_trace unit hs _ ht
  have h : D.reduce (e*b*e) = D.reduce e := by
    rw [map_mul,map_mul,hb,← map_mul,he.idem.eq,← map_mul,he.idem.eq]
  have hh := D.primitive hp hs he
  obtain ⟨v,hv⟩ := he.inverse_of_image (Inside.sandwich he.idem b) D.reduce
    (by rw [h];exact hh.idem) (by rw [h];exact hh.nonzero)
  rw [← hv]
  exact ((htr.left _).right _).left _

end Slice
end Regular

end LieVertices

end
end CommutingLifts
