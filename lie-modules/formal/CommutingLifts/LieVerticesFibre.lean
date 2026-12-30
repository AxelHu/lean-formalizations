module
public import CommutingLifts.LieVerticesCohomology

/-!
# The cohomology of a kernel via an explicit mapping fibre
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Cohomology

variable {R : Type} [CommRing R]

/-- The target window is centred one degree earlier. -/
structure Arrow (A B : Window R) where
  l : A.left →ₗ[R] B.mid
  m : A.mid →ₗ[R] B.right
  comm : ∀ x, m (A.u x) = B.d (l x)

variable {A B C : Window R}

namespace Arrow

variable (f : Arrow A B)

def fibre : Window R where
  left := box R (A.left × B.left)
  mid := box R (A.mid × B.mid)
  right := box R (A.right × B.right)
  u := (A.u.comp (LinearMap.fst R A.left B.left)).prod
    (f.l.comp (LinearMap.fst R A.left B.left) - B.u.comp (LinearMap.snd R A.left B.left))
  d := (A.d.comp (LinearMap.fst R A.mid B.mid)).prod
    (f.m.comp (LinearMap.fst R A.mid B.mid) - B.d.comp (LinearMap.snd R A.mid B.mid))
  dd x := Prod.ext (A.dd x.1) (by
    change f.m (A.u x.1) - B.d (f.l x.1 - B.u x.2) = 0
    rw [f.comm, map_sub, B.dd, sub_zero, sub_self])

theorem fibre_cycles (x : A.mid) (y : B.mid) :
    f.fibre.d (x,y) = 0 ↔ A.d x = 0 ∧ f.m x = B.d y := by
  change (A.d x,f.m x - B.d y) = (0,0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]

/-- Only the kernel in the two lowest degrees is needed to compute H^i. -/
def kernel : Window R where
  left := box R (LinearMap.ker f.l)
  mid := box R (LinearMap.ker f.m)
  right := A.right
  u := (A.u.comp (LinearMap.ker f.l).subtype).codRestrict (LinearMap.ker f.m) (by
    intro x
    change f.m (A.u x.val) = 0
    rw [f.comm, show f.l x.val = 0 from x.property, map_zero])
  d := A.d.comp (LinearMap.ker f.m).subtype
  dd x := A.dd x.val

def kerToFibre : f.kernel.mid →ₗ[R] f.fibre.mid :=
  (LinearMap.ker f.m).subtype.prod 0

/-- Surjectivity in the two degrees below i is used as a lift of
cochains in degree i-1 and of boundaries in degree i-1. -/
def kernelIso (onto : Function.Surjective f.l)
    (lift : ∀ t : B.left, ∃ a, A.u a = 0 ∧ f.l a = B.u t) :
    f.kernel.H ≃ₗ[R] f.fibre.H :=
  f.kernel.byMap f.fibre f.kerToFibre (by
    intro x hx
    apply (f.fibre_cycles x.val 0).mpr
    exact ⟨hx,(show f.m x.val = 0 from x.property).trans (map_zero _).symm⟩) (by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := (f.fibre_cycles x y).mp h
    obtain ⟨z,hz⟩ := onto y
    have h0 : x - A.u z ∈ LinearMap.ker f.m := by
      rw [LinearMap.mem_ker, map_sub, hy, f.comm, hz, sub_self]
    refine ⟨⟨_,h0⟩,(z,0),?_,?_⟩
    · change A.d (x - A.u z) = 0
      rw [map_sub, hx, A.dd, sub_self]
    · apply Prod.ext
      · exact sub_add_cancel _ _
      · change 0 + (f.l z - B.u 0) = y
        simp [hz]) (by
    intro x _
    constructor
    · rintro ⟨⟨z,t⟩,he⟩
      have hz : A.u z = x.val := congrArg Prod.fst he
      have ht : f.l z - B.u t = 0 := congrArg Prod.snd he
      obtain ⟨a,ha,hf⟩ := lift t
      have hk : z - a ∈ LinearMap.ker f.l := by
        rw [LinearMap.mem_ker, map_sub, hf, ht]
      refine ⟨⟨_,hk⟩, Subtype.ext ?_⟩
      change A.u (z - a) = x.val
      rw [map_sub, ha, sub_zero, hz]
    · rintro ⟨z,hz⟩
      refine ⟨(z.val,0), Prod.ext (congrArg Subtype.val hz) ?_⟩
      change f.l z.val - B.u 0 = 0
      rw [show f.l z.val = 0 from z.property, map_zero, sub_zero])

end Arrow
end Cohomology

end LieVertices

end
end CommutingLifts
