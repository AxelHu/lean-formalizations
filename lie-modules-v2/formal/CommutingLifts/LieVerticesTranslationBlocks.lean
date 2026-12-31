module
public import CommutingLifts.LieVerticesGridAffineRight
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Block translations and the automorphisms of the orbit coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open MulAction Actual Equiv
namespace Flags.Partition.Normal.Grid
variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ}

/-- Independent translations of all the free orbits. -/
abbrev Shifts (P : Subgroup (Perm X)) := Index P X → P

def turn (P : Subgroup (Perm X)) : D P →* MulAut (Shifts P) where
  toFun d :=
    { toFun := fun t i => d.1 (t (d.2⁻¹ i))
      invFun := fun t i => d.1.symm (t (d.2 i))
      left_inv := by
        intro t
        funext i
        simp
      right_inv := by
        intro t
        funext i
        simp
      map_mul' := by
        intro t u
        funext i
        exact map_mul d.1 _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro t
    funext i
    rfl
  map_mul' := by
    intro d e
    apply MulEquiv.ext
    intro t
    funext i
    rfl

theorem turn_apply (d : D P) (t : Shifts P) (i : Index P X) :
    turn P d t i = d.1 (t (d.2⁻¹ i)) := rfl

abbrev Blocks (P : Subgroup (Perm X)) := SemidirectProduct (Shifts P) (D P) (turn P)

def rebase (t : Shifts P) : (P × Index P X) ≃ (P × Index P X) where
  toFun z := (t z.2 * z.1, z.2)
  invFun z := ((t z.2)⁻¹ * z.1, z.2)
  left_inv := by rintro ⟨u,i⟩; simp
  right_inv := by rintro ⟨u,i⟩; simp

variable (s : Supported P X p) (B : Grid P X)

def shifted (t : Shifts P) : Grid P X where
  e := (rebase t).trans B.e
  position := fun g i => B.position _ _
  step := by
    intro h g i
    change B.e (t i * (h*g),i) = h • B.e (t i * g,i)
    rw [← mul_assoc,s.1 (t i) h,mul_assoc,B.step]

def realizeBlock (w : Blocks P) : NormGroup P :=
  B.lift (B.shifted s w.left) w.right.1 w.right.2

theorem realize_at (w : Blocks P) (h : P) (i : Index P X) :
    (B.realizeBlock s w).val (B.e (h,i)) =
      B.e (w.left (w.right.2 i) * w.right.1 h, w.right.2 i) := by
  rw [realizeBlock,at_lift]
  rfl

theorem realize_linear (w : Blocks P) :
    P.normalizerMonoidHom (B.realizeBlock s w) = w.right.1 :=
  B.linear_lift _ _ _

theorem realize_slots (w : Blocks P) :
    slots P X (B.realizeBlock s w) = w.right.2 :=
  B.slots_lift _ _ _

end Flags.Partition.Normal.Grid

end LieVertices

end
end CommutingLifts
