module
public import CommutingLifts.LieVerticesRankOneIdeal
public import CommutingLifts.LieVerticesAdjacentOmega

/-!
# From a checked algebra action to the module used by the catalogue
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Packed

open Dynkin Module

variable {K : Type} [Field K] {d n : ℕ} (f : GroupRing K n →ₐ[K] Mat K d)

def action : Representation K (Sn n) (Fin d → K) :=
  (MonoidAlgebra.lift K _ _).symm (Matrix.toLinAlgEquiv'.toAlgHom.comp f)

abbrev Space := (action f).asModule

def coords : Space f ≃ₗ[K] (Fin d → K) := (action f).asModuleEquiv

theorem dim : finrank K (Space f) = d := by
  rw [(coords f).finrank_eq]
  simp

theorem toLin :
    (action f).asAlgebraHom = Matrix.toLinAlgEquiv'.toAlgHom.comp f :=
  (MonoidAlgebra.lift K _ _).apply_symm_apply _

theorem coords_smul (a : GroupRing K n) (v : Space f) :
    coords f (a • v) = (f a).mulVec (coords f v) := by
  rw [coords, Representation.asModuleEquiv_map_smul, toLin]
  exact Matrix.toLinAlgEquiv'_apply _ _

theorem rank (a : GroupRing K n) :
    finrank K (Algebra.lsmul K K (Space f) a).range = (f a).rank := by
  rw [← Matrix.finrank_range_mulVecLin]
  refine ((coords f).ofSubmodules _ _ ?_).finrank_eq
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨_, ⟨v,rfl⟩, rfl⟩
    exact ⟨coords f v, (coords_smul f a v).symm⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨v,rfl⟩ := (coords f).surjective w
    exact ⟨a • v, ⟨v,rfl⟩, coords_smul f a v⟩

theorem full {b : GroupRing K n} {c : Mat K d} (h : f b * c = 1) :
    Function.Bijective (fun v : Space f => b • v) := by
  have hs : Function.Surjective (Algebra.lsmul K K (Space f) b) := by
    intro v
    obtain ⟨w,hw⟩ := (coords f).surjective (c.mulVec (coords f v))
    refine ⟨w, (coords f).injective ?_⟩
    change coords f (b • w) = _
    rw [coords_smul, hw, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  refine ⟨?_,hs⟩
  intro v w he
  replace he := congrArg (fun x => c.mulVec (coords f x)) he
  have h' : c * f b = 1 := mul_eq_one_comm.mp h
  dsimp only at he
  rw [coords_smul, coords_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    h', Matrix.one_mulVec, Matrix.one_mulVec] at he
  exact (coords f).injective he

theorem simple {a b : GroupRing K n} {c : Mat K d} (hd : 0 < d)
    (h : Wrap a b) (hr : (f a).rank = 1) (hb : f b * c = 1) :
    IsSimpleModule (GroupRing K n) (Space f) := by
  let := Module.nontrivial_of_finrank_pos ((dim f).symm ▸ hd : 0 < finrank K (Space f))
  exact h.simple K ((rank f a).trans hr) (full f hb)

end Packed

end LieVertices

end
end CommutingLifts
