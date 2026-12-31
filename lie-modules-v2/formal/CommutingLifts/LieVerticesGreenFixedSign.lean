module
public import CommutingLifts.LieVerticesGreenFixedScalar

/-!
# The fixed-fibre line carries the orbit sign.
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

variable {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {p : ℕ}
    [Fact p.Prime] (h : Source.Elementary P p) (B : Grid P X)
    (K : Type) [Field K] [CharP K p]

local notation "A" => AffineSubspace (ZMod p) (Additive P)
local notation "J" => Full (Set X)
local notation "Z" => Full (Set X) × Full (AffineSubspace (ZMod p) (Additive P))

omit [DecidableEq X] in
theorem fixed_sign :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∃ m : Homology (lin (restriction (⊤ : Subgroup P) (fibre h K).d)) ≃ₗ[K] K,
      ∀ (g : B.H) x, read (restricted_square (h.pgroup.to_subgroup ⊤)
        (fibre h K).hd (fibre h K).square) m
        (cyclePerm (fibreTurn h B g).onFibre
          ((fibreTurn h B g).fibre_entries (fibre h K) (fibre_diff h B K g))) x =
          orbitSign B K g * x := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  let t := Move.hom (delete h) (delete_entry h K)
  let f : BooleanSign.FixedCoh P X K ≃ₗ[K] K :=
    LinearEquiv.ofFinrankEq _ _ ((BooleanSign.fixed_dimension K X P).trans (finrank_self K).symm)
  refine ⟨t.symm.trans f,?_⟩
  intro g x
  let u := Subgroup.inclusion B.H_le g
  let z : ℤ := Perm.sign (slots P X u)
  have ha := BooleanSign.transport (delete h) (delete_entry h K)
    (weylHom P J (toWeyl P u)) (fibreTurn h B g).onFibre
    (weyl_entries (matrix (G := Perm X) K) (toWeyl P u))
    ((fibreTurn h B g).fibre_entries (fibre h K) (fibre_diff h B K g))
    (fixed_square_turn h B g) z (BooleanSign.fixed_hom K X u)
  exact integer_line K _ _ _ _ z ha x

end Green

end LieVertices

end
end CommutingLifts
