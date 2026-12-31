module
public import CommutingLifts.LieVerticesGreenDouble

/-!
# An explicit isomorphism in homology for both coordinate splittings.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Matrix
namespace Green

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {d : Matrix X X K} {e : Matrix Y Y K} {D : Matrix Z Z K}

def retractAt (h : d*d = 0) : Retraction (lin d) :=
  (Retraction.exists_retraction (lin_sq h)).some

namespace Double

variable (a : Double D d e)

local notation "H₀" => Homology (lin D)
local notation "H₁" => Homology (lin d)
local notation "H₂" => Homology (lin e)

local notation "r" => retractAt a.sq
local notation "s" => retractAt a.first
local notation "t" => retractAt a.second

def both : (Z → K) →ₗ[K] H₁ × H₂ :=
  ((s).π.prodMap (t).π).comp a.split.toLinearMap

omit [DecidableEq Z] in
theorem both_apply (v : Z → K) :
    a.both v = ((s).π (a.split v).1,(t).π (a.split v).2) := rfl

theorem both_kill (v : Z → K) : a.both (lin D v) = 0 := by
  rw [a.both_apply,a.diff,(s).kills,(t).kills]
  rfl

theorem both_inj : Function.Injective (a.both.comp (r).ι) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let v := (r).ι x
  have hv : lin D v = 0 := (r).closed x
  change a.both v = 0 at hx
  rw [a.both_apply] at hx
  obtain ⟨h₁,h₂⟩ := a.closed.mp hv
  obtain ⟨y,hy⟩ := (Bundle.Blocks.zero s h₁).mp (congrArg Prod.fst hx)
  obtain ⟨z,hz⟩ := (Bundle.Blocks.zero t h₂).mp (congrArg Prod.snd hx)
  have hw : lin D (a.split.symm (y,z)) = v := by
    apply a.split.injective
    rw [a.diff,a.split.apply_symm_apply]
    exact Prod.ext hy hz
  exact ((r).retract x).symm.trans ((Bundle.Blocks.zero r hv).mpr ⟨_,hw⟩)

theorem both_surj : Function.Surjective (a.both.comp (r).ι) := by
  rintro ⟨x,y⟩
  let v := a.split.symm ((s).ι x,(t).ι y)
  have hv : a.split v = ((s).ι x,(t).ι y) := a.split.apply_symm_apply _
  have h : lin D v = 0 := a.closed.mpr (by
    rw [hv]
    exact ⟨(s).closed _,(t).closed _⟩)
  refine ⟨(r).π v,?_⟩
  rw [LinearMap.comp_apply,Box.restore r a.both a.both_kill h,a.both_apply,hv,(s).retract,
    (t).retract]

def iso : H₀ ≃ₗ[K] H₁ × H₂ :=
  LinearEquiv.ofBijective _ ⟨a.both_inj,a.both_surj⟩

theorem iso_apply {v : Z → K} (h : lin D v = 0) :
    a.iso ((r).π v) = ((s).π (a.split v).1,(t).π (a.split v).2) :=
  Box.restore r a.both a.both_kill h

end Double
end Green

end LieVertices

end
end CommutingLifts
