module
public import CommutingLifts.LieVerticesSliceProjectors

/-!
# A multiplicity-preserving descent on the given primitive projectors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual
namespace Regular

variable {G H K Z Y : Type} [Group G] [Group H] [Field K]
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K G) Y] [IsScalarTower K (MonoidAlgebra K G) Y]
    [AddCommGroup Z] [Module K Z] [Module (MonoidAlgebra K H) Z] [IsScalarTower K (MonoidAlgebra K H) Z]
    [Fintype G]

structure Good (p : ℕ) (D : Slice K G H Y Z) : Prop where
  group : IsPGroup p D.toLayer.U
  invertible : (D.stage.index : K) ≠ 0
  spreads : D.Spreads

namespace Good
variable {p : ℕ} [Fact p.Prime] [CharP K p]
    {D : Slice K G H Y Z} (c : Good p D) [StablePowers (End K Y)]
    {ι : Type} [Fintype ι] (d : Parts K G Y ι)

def project (c : Good p D) : Parts K H Z ι where
  p i := D.reduce (d.p i)
  prim i := D.primitive c.group c.spreads (d.prim i)
  orthogonal i j h := by rw [← map_mul,d.orthogonal i j h,map_zero]
  total := by rw [← map_sum,d.total,map_one]

variable [Fintype H]

theorem projective_iff (i : ι) :
    Projective (MonoidAlgebra K H) ((c.project d).summand i) ↔
      Projective (MonoidAlgebra K G) (d.summand i) := by
  exact (Retract.projector_projective ((c.project d).summandRet i)).symm.trans
    ((D.trace_iff c.group c.spreads c.invertible (d.prim i)).trans
      (Retract.projector_projective (d.summandRet i)))

def projects : (c.project d).Projects ≃ d.Projects where
  toFun x := ⟨x.val,(c.projective_iff d x.val).mp x.property⟩
  invFun x := ⟨x.val,(c.projective_iff d x.val).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Good

omit [Fintype G] in
theorem same_parts {ι : Type} [Fintype ι] (d : Parts K G Y ι) (i j : ι) :
    Nonempty (d.summand i ≃ₗ[MonoidAlgebra K G] d.summand j) ↔ Same (d.p i) (d.p j) := by
  rw [← (d.summandRet i).same (d.summandRet j)]
  let e := invariantEquiv K G Y
  exact ⟨fun h => h.map (B := invariantRing G (End K Y)) e.toRingHom,
    fun h => h.map (B := End (MonoidAlgebra K G) Y) e.symm.toRingHom⟩

namespace Good
variable {p : ℕ} [Fact p.Prime] [CharP K p]
    {D : Slice K G H Y Z} (c : Good p D) [StablePowers (End K Y)]
    {ι : Type} [Fintype ι] (d : Parts K G Y ι)

theorem same (i j : ι) :
    Nonempty ((c.project d).summand i ≃ₗ[MonoidAlgebra K H] (c.project d).summand j) ↔
      Nonempty (d.summand i ≃ₗ[MonoidAlgebra K G] d.summand j) := by
  rw [same_parts,same_parts]
  exact D.same_iff c.group c.spreads (d.prim i) (d.prim j)

end Good
end Regular

end LieVertices

end
end CommutingLifts
