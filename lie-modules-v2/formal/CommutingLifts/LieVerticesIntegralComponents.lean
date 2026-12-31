module
public import CommutingLifts.LieVerticesIntegralCoordinates

/-!
# A decomposition in coset coordinates, with induction acting by right translation.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Actual Dynkin
namespace LieLattice
variable {K G M I : Type} [Field K] [Group G]
    [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M] [Fintype I]

variable {P : I → Subgroup G} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (σ : ∀ i, Representation K (P i) (V i))

def actual (d : Parts K G M I)
    (w : ∀ i, Marks.Whole K (P i) (d.summand i) (σ i).asModule) :
    Higher.Components (Actual.act K G M : Representation K G M) (fun i => Norms.act (σ i)) where
  e := ((partsEquiv d).restrictScalars K).trans
    (LinearEquiv.piCongrRight fun i => (w i).choose.trans (invert (σ i)))
  move g x i := by
    let ei := (w i).choose
    change invert (σ i) (ei ((d.summandRet i).r (MonoidAlgebra.of K G g • x))) =
      Norms.act (σ i) g (invert (σ i) (ei ((d.summandRet i).r x)))
    rw [map_smul]
    exact (congrArg (invert (σ i)) ((w i).choose_spec g _)).trans (invert_shift _ _ _)

variable {W : Type} [AddCommGroup W] [Module K W] (ρ : Representation K G W)

def onRep (d : Parts K G ρ.asModule I)
    (w : ∀ i, Marks.Whole K (P i) (d.summand i) (σ i).asModule) :
    Higher.Components ρ (fun i => Norms.act (σ i)) where
  e := ρ.asModuleEquiv.symm.trans (actual σ d w).e
  move g x i := by
    simp only [LinearEquiv.trans_apply,Representation.asModuleEquiv_symm_map_rho]
    exact (actual σ d w).move g _ i

end LieLattice

end LieVertices

end
end CommutingLifts
