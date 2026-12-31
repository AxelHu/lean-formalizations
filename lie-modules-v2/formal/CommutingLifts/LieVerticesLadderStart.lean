module
public import CommutingLifts.LieVerticesLadderPlaces
public import CommutingLifts.LieVerticesRelativeReindex
public import CommutingLifts.LieVerticesRelativeAugmentation

/-!
# Transport of all translation models and identification of the ordinary augmentation line.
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


variable {G J : Type} [CommGroup G] [CommGroup J] (R : Type) [CommRing R]
open Relative

def shiftEquiv (s : Shift G V) (t : Shift J V)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) : G ≃* J where
  toEquiv := (Equiv.ofBijective s.move hs).trans (Equiv.ofBijective t.move ht).symm
  map_mul' g k := by
    let e := Equiv.ofBijective t.move ht
    change e.symm (s.move (g*k)) = e.symm (s.move g) * e.symm (s.move k)
    apply e.injective
    rw [e.apply_symm_apply,s.add]
    exact ((t.add _ _).trans (congrArg₂ (· + ·)
      (e.apply_symm_apply (s.move g)) (e.apply_symm_apply (s.move k)))).symm

variable [Finite V]

def exchange (s : Shift G V) (t : Shift J V)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) :
    Relabel (Affine.rep p R s) (Affine.rep p R t) where
  φ := shiftEquiv s t hs ht
  e := Affine.rename p R (Affine.reindex p s t hs ht (shiftEquiv s t hs ht))
  move := Affine.reindex_action p R s t hs ht (shiftEquiv s t hs ht)

theorem begin_at_one (s : Shift G V) (hs : Function.Bijective s.move)
    (h : finrank (ZMod p) V = 1) :
    Nonempty (Ladder R (B p) (Affine.rep p R s) 0) := by
  let e : ZMod p ≃ₗ[ZMod p] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [h,Module.finrank_self])
  let t : Shift (B p) V := ⟨fun g => e g.toAdd,fun _ _ => map_add e _ _⟩
  have ht : Function.Bijective t.move := e.bijective.comp Multiplicative.toAdd.bijective
  let d : Ladder R (B p) (Affine.rep p R t) 0 :=
    Ladder.ofAugmentation (Affine.augmentation p R t ht h)
      (Affine.augmentation_injective p R t ht h)
      (Affine.augmentation_move p R t ht h) (Affine.augmentation_exact p R t ht h)
  exact ⟨d.change (exchange R t s ht hs)⟩

end Recurring

end LieVertices

end
end CommutingLifts
