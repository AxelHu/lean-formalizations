module
public import CommutingLifts.LieVerticesLadderRecursion
public import CommutingLifts.LieVerticesLadderPassage

/-!
# All elementary affine lattices satisfy the coefficient hypotheses, including the trivial group.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Higher Higher.PrimeLine
open Flags.Flat
open scoped Flags.Flat.Shift
namespace Recurring

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]


open Relative
variable [Finite V]

theorem listed (R : Type) [CommRing R] {G : Type} [CommGroup G] (s : Shift G V)
    (hs : Function.Bijective s.move) :
    Listed (B p) (Affine.rep p R s) (finrank (ZMod p) V) := by
  cases h : finrank (ZMod p) V with
  | zero =>
    let := Module.finrank_zero_iff.mp h
    let := hs.1.subsingleton
    exact .zero (Affine.scalar p R V h)
  | succ m =>
    obtain ⟨d⟩ := ladder R s hs h
    exact .positive d ⟨MulEquiv.refl _,LinearEquiv.refl _ _,fun _ _ => rfl⟩

end Recurring

namespace Source.Elementary
variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]

theorem listed (h : Elementary G p) (R : Type) [CommRing R] :
    Listed (B p) (h.translation R) (Shift.height p G) := by
  let := h.abelian
  let := h.vector
  rw [← h.action.shift_rank (p := p) h.regular]
  exact Recurring.listed R h.action h.regular

end Source.Elementary

end LieVertices

end
end CommutingLifts
