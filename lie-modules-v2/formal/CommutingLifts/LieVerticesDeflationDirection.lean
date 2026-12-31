module
public import CommutingLifts.LieVerticesDeflationLinear

/-!
# The fixed module and norm use the kernel of the induced linear map, with the same action.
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

theorem along_rep (g : G) : Affine.rep p R (along t φ) g = Affine.rep p R t (φ g) := by
  rw [Affine.translation_rep,Affine.translation_rep]
  change (Affine.translation p R (t.move (φ g⁻¹))).toLinearMap = _
  rw [map_inv]

omit [Finite W] in
theorem induced_norm [Fintype φ.ker] (hs : Function.Bijective s.move)
    (ht : Function.Bijective t.move) :
    (Norms.sub (Affine.rep p R s) φ.ker).norm =
      Affine.norm p R (linear s t φ p hs).ker := by
  exact Affine.rep_norm p R (along s φ.ker.subtype) _ (direction s t φ p hs ht) (fun _ => rfl)

omit [Finite W] in
theorem induced_fixed (hs : Function.Bijective s.move) (ht : Function.Bijective t.move) :
    Norms.fixed (Norms.sub (Affine.rep p R s) φ.ker) =
      Affine.fixed p R (linear s t φ p hs).ker := by
  exact Affine.rep_fixed p R (along s φ.ker.subtype) _ (direction s t φ p hs ht) (fun _ => rfl)

def quotient (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] [Module (ZMod p) W]
    (hφ : Function.Surjective φ) (hs : Function.Bijective s.move)
    (ht : Function.Bijective t.move) : (V ⧸ (linear s t φ p hs).ker) ≃ₗ[ZMod p] W :=
  (linear s t φ p hs).quotKerEquivOfSurjective (linear_onto s t φ hφ hs ht)

omit [Finite V] [Finite W] in
theorem quotient_move (g : G) :
    quotient s t φ p hφ hs ht ((linear s t φ p hs).ker.mkQ (s.move g)) = (along t φ).move g :=
  linear_apply (p := p) s t φ hs g

end Deflation

end LieVertices

end
end CommutingLifts
