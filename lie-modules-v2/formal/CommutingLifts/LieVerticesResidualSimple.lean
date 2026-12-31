module
public import CommutingLifts.LieVerticesSplitSymActual
public import CommutingLifts.LieVerticesAbsoluteSplit

/-!
# An endomorphism of a projective indecomposable has scalar image on its simple head.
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

def Scalar (K G U : Type) [Field K] [Group G] [AddCommGroup U] [Module K U]
    [Module (MonoidAlgebra K G) U] [IsScalarTower K (MonoidAlgebra K G) U] :=
  ∀ f : End (MonoidAlgebra K G) U, ∃ a : K, ¬IsUnit (f - a • 1)

variable {D : Type} [AddCommGroup D] [Module K D] [Module (MonoidAlgebra K G) D]
    [IsScalarTower K (MonoidAlgebra K G) D] [IsSimpleModule (MonoidAlgebra K G) D]
    {π : U →ₗ[MonoidAlgebra K G] D}

theorem on_head (h : Head.Cover π) (hs : ∀ f : End A D, ∃ a : K, ∀ x, f x = a • x) :
    Scalar K G U := by
  intro f
  obtain ⟨g,hg⟩ := Head.factor h (π.comp f)
  obtain ⟨a,ha⟩ := hs g
  refine ⟨a,?_⟩
  intro hu
  have he (x : U) : π ((f - a • (1 : End A U)) x) = 0 := by
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub]
    change π (f x) - (π.restrictScalars K) (a • x) = 0
    rw [map_smul]
    exact sub_eq_zero.mpr ((hg x).trans (ha _))
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  apply Head.nonzero h
  apply LinearMap.ext
  intro x
  have hx : (f - a • (1 : End A U)) (u x) = x := LinearMap.congr_fun hu _
  exact (congrArg π hx).symm.trans (he _)

theorem symmetric {t : ℕ} {T : Type} [AddCommGroup T] [Module K T]
    [Module (GroupRing K t) T] [IsScalarTower K (GroupRing K t) T]
    [Module.Finite K T] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hi : Indecomposable (GroupRing K t) T) (hp : Projective (GroupRing K t) T) :
    Scalar K (Sn t) T := by
  let _ := hi.1
  let _ := Module.Finite.of_restrictScalars_finite K (GroupRing K t) T
  obtain ⟨J,hJ⟩ := IsCoatomic.exists_coatom (Submodule (GroupRing K t) T)
  let _ := isSimpleModule_iff_isCoatom.mpr hJ
  let _ := group_stable (K := K) (G := Sn t) (P := T)
  have hf : J.mkQ ≠ 0 := by
    intro h
    exact hJ.1 ((Submodule.ker_mkQ J).symm.trans (LinearMap.ker_eq_top.mpr h))
  exact on_head (Head.of_projective hi hp hf) (SplitSym.simple_split K p t (T ⧸ J))

end Residual

end LieVertices

end
end CommutingLifts
