module
public import CommutingLifts.LieVerticesDeflationDirection
public import CommutingLifts.LieVerticesIndFixedBounded

/-!
# Translation invariants as copies of the affine module on the quotient, with its action.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Relative Relative.Primal Flags.Flat
open scoped Relative.Affine Flags.Flat.Shift TensorProduct
namespace Deflation

variable {p : ℕ} [Fact p.Prime] {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] [Finite V] [Finite W]
    {G T : Type} [Group G] [Group T] (R : Type) [CommRing R]

variable (s : Shift G V) (t : Shift T W) (φ : G →* T) (hφ : Function.Surjective φ)
    (hs : Function.Bijective s.move) (ht : Function.Bijective t.move)

variable (hp : ∀ x : R, (p : R) * x = 0 → x = 0)
open IndFixed

def coordinates (hφ : Function.Surjective φ) (hs : Function.Bijective s.move)
    (ht : Function.Bijective t.move) (hp : ∀ x : R, (p : R) * x = 0 → x = 0) :
    invariants (Affine.rep p R s) φ ≃ₗ[R] (copies p V W → Affine.M p R W) :=
  (LinearEquiv.ofEq _ _ (induced_fixed (p := p) R s t φ hs ht)).trans
    (takeFixed R (quotient s t φ p hφ hs ht) hp)

def factors (hφ : Function.Surjective φ) (hs : Function.Bijective s.move)
    (ht : Function.Bijective t.move) (hp : ∀ x : R, (p : R) * x = 0 → x = 0) :
    Higher.Components (A := ↥(invariants (Affine.rep p R s) φ))
      (N := fun _ : copies p V W => Affine.M p R W) (deflate (Affine.rep p R s) φ hφ)
      (fun _ : copies p V W => Affine.rep p R t) where
  e := coordinates R s t φ hφ hs ht hp
  move u x i := by
    obtain ⟨g,rfl⟩ := hφ u
    let U := (linear s t φ p hs).ker
    let y := LinearEquiv.ofEq _ _ (induced_fixed (p := p) R s t φ hs ht)
    let E := quotient s t φ p hφ hs ht
    have hy : y (deflate (Affine.rep p R s) φ hφ (φ g) x) =
        Affine.fixedRep p R U s g (y x) := by
      apply Subtype.ext
      rw [Affine.fixedRep_apply]
      unfold y
      rw [Affine.value_eq,Affine.value_eq,deflate_move]
    change takeFixed R E hp (y _) i = Affine.rep p R t (φ g) (takeFixed R E hp (y x) i)
    rw [hy,← along_rep (p := p) R t φ g]
    exact takeFixed_action R E hp s (along t φ)
      (quotient_move (p := p) s t φ hφ hs ht) g (y x) i

end Deflation

end LieVertices

end
end CommutingLifts
