module
public import CommutingLifts.LieVerticesGreenSupport

/-!
# Ranges of the supported and full projectors in the common module.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Actual Module MulAction
namespace Green
variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    {M : Type} [AddCommGroup M] [Module K M] [Module (MonoidAlgebra K G) M]
    [IsScalarTower K (MonoidAlgebra K G) M]

local notation "I" => indSpace K P S
local notation "J" => inducedRep K P S
local notation "B" => Ambient K G M P S

variable (M) (A : InducedCorner.Data K P H S D T) [Fintype D] [DecidableEq D]
    (h : H ≤ NormGroup P)

def rightRead : B →ₗ[K] I :=
  (inducedRep K P S).asModuleEquiv.toLinearMap.comp
    ((LinearMap.snd K M (inducedRep K P S).asModule).comp tandem.toLinearMap)

omit [Module (MonoidAlgebra K G) M] [IsScalarTower K (MonoidAlgebra K G) M] in
theorem right_east (u : End K I) (v : B) :
    rightRead M (east M u v) = u (rightRead M v) :=
  (inducedRep K P S).asModuleEquiv.apply_symm_apply _

theorem right_move (g : G) (v : B) : rightRead M (act K G B g v) = shift g (rightRead M v) := by
  rw [north]
  exact (inducedRep K P S).asModuleEquiv.apply_symm_apply _

def eastRange (u : End K I) : (east M u).range ≃ₗ[K] u.range where
  toFun x := ⟨rightRead M x.val,by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨rightRead M v,by rw [← hv,right_east]⟩⟩
  map_add' x y := Subtype.ext (map_add (rightRead M) _ _)
  map_smul' c x := Subtype.ext (map_smul (rightRead M) c _)
  invFun y := ⟨(0,(inducedRep K P S).asModuleEquiv.symm y.val),by
    obtain ⟨v,hv⟩ := y.property
    refine ⟨(0,(inducedRep K P S).asModuleEquiv.symm v),?_⟩
    exact congrArg (fun z => ((0 : M),(inducedRep K P S).asModuleEquiv.symm z))
      ((congrArg u ((inducedRep K P S).asModuleEquiv.apply_symm_apply v)).trans hv)⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨v,hv⟩ := x.property
    exact (congrArg (fun w : B => ((0 : M),(inducedRep K P S).asModuleEquiv.symm (rightRead M w)))
      hv.symm).trans ((congrArg (fun z => ((0 : M),(inducedRep K P S).asModuleEquiv.symm z))
      (right_east M u v)).trans hv)
  right_inv y := Subtype.ext ((inducedRep K P S).asModuleEquiv.apply_symm_apply y.val)

def supportedEquiv :
    (near M A h).val.range ≃ₗ[K] A.localSpace h :=
  (eastRange M (A.localProj h)).trans (A.localRangeEquiv h)

theorem supported_move (g : NormGroup P) (x y : (near M A h).val.range)
    (hy : y.val = act K G B g.val x.val) :
    supportedEquiv M A h y = shift g (supportedEquiv M A h x) := by
  refine Eq.trans (congrArg (A.localRangeEquiv h) ?_)
    (A.localRangeEquiv_shift h g (eastRange M (A.localProj h) x))
  exact Subtype.ext ((congrArg (rightRead M) hy).trans (right_move M _ _))

def originalEquiv :
    (full M A).val.range ≃ₗ[K] indSpace K H A.tensorRep.asModule :=
  (eastRange M A.proj).trans A.rangeEquiv

theorem original_move (g : G) (x y : (full M A).val.range)
    (hy : y.val = act K G B g x.val) :
    originalEquiv M A y = shift g (originalEquiv M A x) := by
  refine Eq.trans (congrArg A.rangeEquiv ?_)
    (A.rangeEquiv_shift g (eastRange M A.proj x))
  exact Subtype.ext ((congrArg (rightRead M) hy).trans (right_move M _ _))

end Green

end LieVertices

end
end CommutingLifts
