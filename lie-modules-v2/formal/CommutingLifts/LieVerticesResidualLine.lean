module
public import CommutingLifts.LieVerticesResidualModel
public import CommutingLifts.LieVerticesTrackedHomology

/-!
# A one-dimensional fixed homology line detects scalar residues.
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

variable [Fintype G] {P : Subgroup G} {Y : Type}
    [AddCommGroup Y] [Module K Y] [Module (MonoidAlgebra K (Weyl P)) Y]
    [IsScalarTower K (MonoidAlgebra K (Weyl P)) Y]

omit [Fintype G] in
theorem line [FiniteDimensional K Y] (hy : finrank K Y = 1) : Scalar K (Weyl P) Y := by
  have he := (finrank_pos_iff_of_free (R := K) (M := Y)).mp (hy.symm ▸ Nat.zero_lt_one)
  obtain ⟨y,hy0⟩ := exists_ne (0 : Y)
  intro f
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' y hy0).mp hy (f y)
  have hf : f = a • (1 : End (MonoidAlgebra K (Weyl P)) Y) := by
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' y hy0).mp hy z
    change f.restrictScalars K (c • y) = a • (c • y)
    rw [map_smul,LinearMap.restrictScalars_apply,← ha,smul_comm]
  exact ⟨a,by rw [hf,sub_self]; exact not_isUnit_zero⟩

theorem from_line [FiniteDimensional K Y] (c : Model K P M Y)
    (hc : ∀ r : K, c.realize (localize P (homothety K G M r)) = homothety K (Weyl P) Y r)
    (hy : finrank K Y = 1) :
    Scalar K G M := by
  refine via (lift (c.realize.toRingHom.comp (localize P))) ?_ (line hy)
  intro a
  exact (congrArg (invariantEquiv K (Weyl P) Y).symm (hc a)).trans
    ((invariantEquiv K (Weyl P) Y).symm_apply_apply _)

end Residual

end LieVertices

end
end CommutingLifts
