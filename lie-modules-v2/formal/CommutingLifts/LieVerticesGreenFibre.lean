module
public import CommutingLifts.LieVerticesGreenFront
public import CommutingLifts.LieVerticesGreenExtension
public import CommutingLifts.LieVerticesBoxMatch
public import CommutingLifts.LieVerticesBooleanSignWeyl
public import CommutingLifts.LieVerticesGreenMixedAction

/-!
# The Boolean-first fibre and its stabilizer action.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Actual MulAction Equiv
open Flags Flags.Symmetry Flags.Partition.Normal
open scoped Flags.Boolean Flags.Symmetry Flags.Flat
namespace Green

def character (K X : Type) [Field K] [Fintype X] [DecidableEq X] : Perm X →* K where
  toFun g := ((g.sign : ℤ) : K)
  map_one' := by rw [map_one,Units.val_one,Int.cast_one]
  map_mul' g h := by rw [map_mul,Units.val_mul,Int.cast_mul]

variable {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {p : ℕ}
    [Fact p.Prime] (h : Source.Elementary P p) (B : Grid P X)
    (K : Type) [Field K] [CharP K p]

local notation "A" => AffineSubspace (ZMod p) (Additive P)
local notation "J" => Full (Set X)
local notation "Z" => Full (Set X) × Full (AffineSubspace (ZMod p) (Additive P))

abbrev fibre :=
  letI := h.abelian
  letI := h.vector
  letI := h.action.symmetry (ZMod p)
  ((up P (Set X) K).prod (Symmetry.down P A K)).adjust (-(Flat.Shift.height p P : ℤ))

omit [Fintype X] [DecidableEq X] in
theorem fibre_left (u : P) :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∀ v : Z, Subgroup.inclusion B.le_H u • v = u • v := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  intro v
  apply Prod.ext
  · exact same_action (Subgroup.inclusion B.le_H u) u (fun _ : Set X => rfl) v.1
  · exact flat_left h B u v.2

omit [DecidableEq X] [CharP K p] in
theorem fibre_diff :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∀ (g : B.H) x y, (fibre h K).d (g • x) (g • y) = (fibre h K).d x y := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  exact ((up B.H (Set X) K).prod (Symmetry.down B.H A K)).hd

omit [CharP K p] [Fact p.Prime] in
theorem sign_value (g : B.H) (x : (up B.H (Set X) K).H) :
    (up B.H (Set X) K).rep g x = character K X g.val • x := by
  rw [BooleanSign.rep_apply]
  have eq : (toPerm g : Perm X) = g.val := Equiv.ext fun _ => rfl
  rw [eq]
  exact (Int.cast_smul_eq_zsmul K (Perm.sign g.val : ℤ) x).symm

end Green

end LieVertices

end
end CommutingLifts
