module
public import CommutingLifts.LieVerticesBundleHomology

/-!
# Induction of complexes is block diagonal both before and after taking fixed points
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix MulAction Actual
namespace Bundle

variable {G X K : Type} [Group G] {P V : Subgroup G} [Field K] [Fintype G]
    [Fintype X] [MulAction P X] (a : Box.System P K X)

def diagonal : Matrix (Cell P X) (Cell P X) K :=
  fun i j => if i.slot = j.slot then a.d i.label j.label else 0

def big : Blocks (diagonal a) (fun _ : G ⧸ P => a.d) where
  e := { toFun := fun u => ⟨u.1,u.2⟩
         invFun := fun u => ⟨u.slot,u.label⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl }
  same _ _ _ := ite_eq_left rfl
  off _ _ h _ _ := ite_eq_right h

theorem diagonal_square : diagonal a * diagonal a = 0 := by
  let : DecidableEq X := Classical.decEq _
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_mul,map_zero]
  apply LinearMap.ext
  intro v
  change lin (diagonal a) (lin (diagonal a) v) = 0
  apply (big a).inject
  intro i
  rw [(big a).differential,(big a).differential,map_zero]
  exact (mulVec_mulVec _ a.d a.d).trans (by rw [a.square,zero_mulVec])

def induced : Box.System G K (Cell P X) where
  w c := a.w c.label
  d := diagonal a
  hw g c := a.hw (twist g c.slot) c.label
  hd g i j := by
    have he : g • i.slot = g • j.slot ↔ i.slot = j.slot :=
      (toPerm g : Equiv.Perm (G ⧸ P)).injective.eq_iff
    change (if g • i.slot = g • j.slot then
      a.d (twist g i.slot • i.label) (twist g j.slot • j.label) else 0) = _
    rw [if_congr he rfl rfl]
    by_cases h : i.slot = j.slot
    · rw [ite_eq_left h,h,a.hd,diagonal,ite_eq_left h]
    · rw [ite_eq_right h,diagonal,ite_eq_right h]
  step i j h := by
    unfold diagonal
    rw [a.step i.label j.label h,ite_self]
  square := diagonal_square a

def small (V : Subgroup G) : Blocks (restriction V (induced a).d)
    (fun i : fixedPoints V (G ⧸ P) => restriction (seen i) a.d) where
  e := cells
  same _ _ _ := ite_eq_left rfl
  off _ _ h _ _ := ite_eq_right (fun e => h (Subtype.ext e))

theorem at_induced [DecidableEq X] (n : ℤ)
    (h : ∀ i : fixedPoints V (G ⧸ P), a.At (seen i) n) :
    (induced a).At V n :=
  (small a V).concentrated h

end Bundle

end LieVertices

end
end CommutingLifts
