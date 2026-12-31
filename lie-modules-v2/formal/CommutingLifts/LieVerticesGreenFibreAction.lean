module
public import CommutingLifts.LieVerticesGreenFibre

/-!
# The global fibre is the affine source twisted by the full permutation sign.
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

theorem fibre_action :
    letI := h.abelian
    letI := h.vector
    letI := flatOrder h B
    letI := h.action.symmetry (ZMod p)
    ∃ e : (fibre h K).H ≃ₗ[K] h.affine K, ∀ g : B.H,
      read (fibre h K).square e (cyclePerm (toPerm g) (fibre_diff h B K g)) =
        character K X g.val • extension h B K g := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  have reg : Function.Bijective h.action.move :=
    ⟨fun _ _ e => congrArg Additive.toMul e,fun y => ⟨y.toMul,rfl⟩⟩
  have cb := (Symmetry.down P A K).at_bot
    (Flat.Shift.chains_at K (h.pgroup.to_subgroup ⊥) h.action reg)
  have c := from_bot (Symmetry.down B.H A K) cb
  have q := Boolean.orbits (G := B.H) (X := X) K
    (IsPGroup.of_card (p := p) (G := (⊥ : Subgroup B.H)) (n := 0) (by simp))
  obtain ⟨f,hf⟩ := front (up B.H (Set X) K) (Symmetry.down B.H A K) q c
    (Boolean.line K) (fun g => character K X g.val) (sign_value B K)
    (h.rep K).asModuleEquiv.symm
  exact ⟨f,hf⟩

end Green

end LieVertices

end
end CommutingLifts
