module
public import CommutingLifts.LieVerticesResidualCut
public import CommutingLifts.LieVerticesFlagScalar

/-!
# Scalar residue descends along a comparison without a surjectivity requirement.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace Residual

variable {K G M U : Type} [Field K] [Group G] [AddCommGroup M] [Module K M]
    [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M]
    [AddCommGroup U] [Module K U] [Module (MonoidAlgebra K G) U]
    [IsScalarTower K (MonoidAlgebra K G) U]

local notation "A" => MonoidAlgebra K G
variable {H N : Type} [Group H] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K H) N] [IsScalarTower K (MonoidAlgebra K H) N]

local notation "B" => MonoidAlgebra K H

theorem via (φ : End A U →+* End B N) (hφ : ∀ a : K, φ (a • 1) = a • 1)
    (hs : Scalar K H N) : Scalar K G U := by
  intro x
  obtain ⟨a,ha⟩ := hs (φ x)
  refine ⟨a,fun h => ha ?_⟩
  rw [← hφ,← map_sub]
  exact h.map φ

variable (s : Retract (MonoidAlgebra K G) M U)
    (Φ : invariantRing G (End K M) →+* invariantRing H (End K N))

def lift : End A M →+* End B N :=
  (invariantEquiv K H N).symm.toRingHom.comp (Φ.comp (invariantEquiv K G M).toRingHom)

theorem corner (hs : Scalar K H ((lift Φ) s.proj).range)
    (hφ : ∀ a : K, Φ (homothety K G M a) = homothety K H N a) :
    Scalar K G U := by
  let t := Retract.ofIdem (s.idem.map (lift Φ))
  exact via (cut s t (lift Φ) rfl)
    (cut_scalar s t (lift Φ) rfl (fun a => (congrArg (invariantEquiv K H N).symm
      (hφ a)).trans ((invariantEquiv K H N).symm_apply_apply _))) hs

end Residual

end LieVertices

end
end CommutingLifts
