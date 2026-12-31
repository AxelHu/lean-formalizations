module
public import CommutingLifts.LieVerticesFlatDegree
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Translation actions on the lattice of all affine flats
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module AffineSubspace
namespace Flags.Flat
variable {V G : Type} [AddCommGroup V] [Group G]

structure Shift (G V : Type) [Group G] [AddCommGroup V] where
  move : G → V
  add : ∀ g h, move (g*h) = move g + move h

namespace Shift

variable (s : Shift G V)

theorem one : s.move 1 = 0 := by simpa using (s.add 1 1).symm

theorem inv (g : G) : s.move g⁻¹ = -s.move g :=
  eq_neg_of_add_eq_zero_left (by rw [← s.add,inv_mul_cancel,s.one])

variable (R : Type) [Field R] [Module R V]

def translate (x : V) (A : AffineSubspace R V) : AffineSubspace R V :=
  A.map (AffineEquiv.constVAdd R V x).toAffineMap

theorem mem_translate {x y : V} {A : AffineSubspace R V} :
    y ∈ translate R x A ↔ y - x ∈ A := by
  rw [translate,AffineSubspace.mem_map]
  change (∃ z ∈ A, x + z = y) ↔ _
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [add_sub_cancel_left]
  · exact fun h => ⟨_,h,by abel⟩

def shift (x : V) : AffineSubspace R V ≃o AffineSubspace R V where
  toFun := translate R x
  invFun := translate R (-x)
  left_inv A := AffineSubspace.ext fun y => by simp [mem_translate]
  right_inv A := AffineSubspace.ext fun y => by simp [mem_translate]
  map_rel_iff' := by
    intro A B
    constructor
    · intro h y hy
      have hm : y + x ∈ translate R x A := by rw [mem_translate,add_sub_cancel_right]; exact hy
      simpa only [mem_translate,add_sub_cancel_right] using (show y + x ∈ translate R x B from h hm)
    · exact AffineSubspace.map_mono _

@[instance_reducible] def symmetry : Symmetry G (AffineSubspace R V) where
  relabel g := shift R (s.move g)
  identity A := AffineSubspace.ext fun y => by
    change y ∈ translate R (s.move 1) A ↔ _
    rw [mem_translate,s.one,sub_zero]
  product g h A := AffineSubspace.ext fun y => by
    change y ∈ translate R (s.move (g*h)) A ↔
      y ∈ translate R (s.move g) (translate R (s.move h) A)
    rw [mem_translate,mem_translate,mem_translate,s.add,sub_add_eq_sub_sub]

end Shift
end Flags.Flat

end LieVertices

end
end CommutingLifts
