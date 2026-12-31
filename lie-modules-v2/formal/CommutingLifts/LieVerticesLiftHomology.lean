module
public import CommutingLifts.LieVerticesLiftResidue
public import CommutingLifts.LieVerticesNormChangeSplit
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Actual homology is finite projective, hence free over a local ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Matrix
namespace HomotopyLift

variable {R X : Type} [CommRing R] {w : X → ℤ} {n j k : ℤ}

local notation "M" => Matrix X X R

variable [Fintype X] {d r : Matrix X X R}

abbrev Z (d : M) := LinearMap.ker d.mulVecLin

def boundaries (d : M) : Submodule R (Z d) := d.mulVecLin.range.comap (Z d).subtype

abbrev H (d : M) := (Z d) ⧸ boundaries d

def q (d : M) : Z d →ₗ[R] H d := (boundaries d).mkQ

variable [DecidableEq X] (c : Contraction w d n r)
namespace Contraction

include c in
theorem closes (x : X → R) : r *ᵥ x ∈ Z d := by
  change d *ᵥ (r *ᵥ x) = 0
  rw [mulVec_mulVec,c.closed,zero_mulVec]

def sectionMap : H d →ₗ[R] (X → R) :=
  (boundaries d).liftQ (r.mulVecLin.comp (Z d).subtype) (by
    intro v hv
    obtain ⟨x,hx⟩ := (show v.val ∈ d.mulVecLin.range from hv)
    change r *ᵥ v.val = 0
    rw [← hx]
    exact (mulVec_mulVec x r d).trans (by rw [c.kills,zero_mulVec]))

def proj : (X → R) →ₗ[R] H d :=
  (q d).comp (r.mulVecLin.codRestrict (Z d) (closes c))

theorem section_at (v : Z d) : c.sectionMap (q d v) = r *ᵥ v.val := rfl
theorem proj_at (x : X → R) : c.proj x = q d ⟨r *ᵥ x,c.closes x⟩ := rfl

theorem on_cycles (v : Z d) : c.proj v.val = q d v := by
  obtain ⟨t,ht⟩ := c.homotopy
  rw [proj_at,eq_comm,← sub_eq_zero,← map_sub]
  change (boundaries d).mkQ _ = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  change v.val - r *ᵥ v.val ∈ d.mulVecLin.range
  refine ⟨t *ᵥ v.val,?_⟩
  have e := congrArg (fun m => m *ᵥ v.val) ht
  rw [add_mulVec,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    show d *ᵥ v.val = 0 from v.property,mulVec_zero,add_zero,one_mulVec] at e
  exact eq_sub_of_add_eq' e

theorem left (x : H d) : c.proj (c.sectionMap x) = x := by
  obtain ⟨v,rfl⟩ := (boundaries d).mkQ_surjective x
  exact (c.on_cycles ⟨_,c.closes v.val⟩).trans (c.on_cycles v)

theorem onto : Function.Surjective c.proj := fun x => ⟨_,c.left x⟩

include c in
theorem projective : Projective R (H d) :=
  Projective.of_split c.sectionMap c.proj (LinearMap.ext c.left)

include c in
theorem finite : Module.Finite R (H d) := Module.Finite.of_surjective c.proj c.onto

include c in
theorem free [IsLocalRing R] : Free R (H d) := by
  let _ := c.projective
  let _ := c.finite
  exact Module.free_of_flat_of_isLocalRing

end Contraction
end HomotopyLift

end LieVertices

end
end CommutingLifts
