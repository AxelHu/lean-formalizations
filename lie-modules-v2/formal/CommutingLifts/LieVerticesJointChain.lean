module
public import CommutingLifts.LieVerticesLocalActual
public import CommutingLifts.LieVerticesClassification
public import CommutingLifts.LieVerticesBoxSystem

/-!
# Chain maps on matrix complexes with no global permutation basis
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential FlagAction Actual ChainPass Matrix MulAction
namespace Joint

variable {G X Y Z K : Type} [Group G] [Field K]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

structure Data (G K X : Type) [Group G] [Field K] [Fintype X] [DecidableEq X] where
  d : Matrix X X K
  ρ : G →* Matrix X X K
  comm : ∀ g : G, d * ρ g = ρ g * d
  square : d*d = 0

namespace Data

abbrev h (a : Data G K X) := LocalBasis.hom a.comm a.square
abbrev space (a : Data G K X) := a.h.asModule

end Data

structure Arrow (A : Data G K X) (B : Data G K Y) where
  f : Matrix Y X K
  closed : B.d * f = f * A.d
  linear : ∀ g : G, B.ρ g * f = f * A.ρ g

variable {A : Data G K X} {B : Data G K Y} {C : Data G K Z}

namespace Arrow

omit [DecidableEq X] [DecidableEq Y] in
theorem commute {b : Matrix Y Y K} {a : Matrix X X K} {f : Matrix Y X K}
    (h : b * f = f * a) (x : X → K) :
    b.mulVecLin (f.mulVecLin x) = f.mulVecLin (a.mulVecLin x) := by
  change b *ᵥ (f *ᵥ x) = f *ᵥ (a *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec,h]

variable (t : Arrow A B)

theorem chain : Chain (lin A.d) (lin B.d) t.f.mulVecLin := commute t.closed

def slide : Homology (lin A.d) →ₗ[K] Homology (lin B.d) := push t.chain

theorem equivariant (g : G) (x : Homology (lin A.d)) :
    B.h g (t.slide x) = t.slide (A.h g x) := by
  unfold Data.h
  rw [LocalBasis.hom_apply,LocalBasis.hom_apply]
  exact ChainPass.square t.chain (LocalBasis.on_vectors B.comm g)
    (LocalBasis.on_vectors A.comm g) t.chain (commute (t.linear g)) x

def hom : A.space →ₗ[MonoidAlgebra K G] B.space :=
  let f := B.h.asModuleEquiv.symm.toLinearMap.comp (t.slide.comp A.h.asModuleEquiv.toLinearMap)
  { f.toAddMonoidHom with
    map_smul' := linear_of_generators f (by
      intro g v
      have hg := A.h.asModuleEquiv_symm_map_rho g (A.h.asModuleEquiv v)
      rw [LinearEquiv.symm_apply_apply] at hg
      change B.h.asModuleEquiv.symm (t.slide (A.h.asModuleEquiv
        (MonoidAlgebra.of K G g • v))) =
        MonoidAlgebra.of K G g • B.h.asModuleEquiv.symm (t.slide (A.h.asModuleEquiv v))
      rw [← hg,LinearEquiv.apply_symm_apply,← t.equivariant]
      exact B.h.asModuleEquiv_symm_map_rho _ _) }

theorem hom_at (x : Homology (lin A.d)) :
    t.hom (A.h.asModuleEquiv.symm x) = B.h.asModuleEquiv.symm (t.slide x) := by
  change B.h.asModuleEquiv.symm (t.slide (A.h.asModuleEquiv (A.h.asModuleEquiv.symm x))) = _
  rw [LinearEquiv.apply_symm_apply]

end Arrow

structure Section (A : Data G K X) (B : Data G K Y) where
  i : Arrow A B
  r : Arrow B A
  left : r.f * i.f = 1

def Section.retract (s : Section A B) : Retract (MonoidAlgebra K G) B.space A.space where
  i := s.i.hom
  r := s.r.hom
  left v := by
    obtain ⟨x,rfl⟩ := A.h.asModuleEquiv.symm.surjective v
    rw [Arrow.hom_at,Arrow.hom_at]
    apply congrArg
    apply ChainPass.retract s.i.chain s.r.chain
    intro y
    change s.r.f *ᵥ (s.i.f *ᵥ y) = y
    rw [mulVec_mulVec,s.left,one_mulVec]

end Joint

end LieVertices

end
end CommutingLifts
