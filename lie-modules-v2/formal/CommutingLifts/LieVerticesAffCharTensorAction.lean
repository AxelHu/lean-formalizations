module
public import CommutingLifts.LieVerticesAffCharStabilizer

/-!
# Naturality on the norm image under the linear stabilizer
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Relative Primal OrderDual
open scoped Flags.Flat.Shift Relative.Affine

namespace Stabilizer

variable {V : Type} [AddCommGroup V] {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (U : Submodule (ZMod p) V) (e : V ≃ₗ[ZMod p] V)
    (he : ∀ v, U.mkQ (e v) = U.mkQ v)

variable [Finite V] (R : Type) [CommRing R]

theorem quotient_perm (z : Space (ZMod p) (ZMod p × (V ⧸ U))) :
    (Affine.quotientSymmetry p U (ambient U e he)).perm z = z := by
  let d := ambient U e he
  change toDual ((ofDual z).map (induced (Affine.lift_surjective p U.mkQ_surjective)
    rfl d.e d.sub).toLinearMap) = z
  rw [trivial_quotient U e he]
  change toDual ((ofDual z).map LinearMap.id) = z
  rw [Submodule.map_id]
  rfl

theorem quotient_factor :
    (Affine.quotientSymmetry p U (ambient U e he)).pull R R =
      LinearEquiv.refl R (Affine.M p R (V ⧸ U)) := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext a
  change f.val (a.map (Affine.quotientSymmetry p U (ambient U e he)).perm) = f.val a
  have hid : ⇑(Affine.quotientSymmetry p U (ambient U e he)).perm = id :=
    funext (quotient_perm U e he)
  rw [hid,List.map_id]

theorem tensor_action (x : LinearMap.range (Affine.norm p R U)) :
    Affine.normFactors p R U (Affine.normSymmetry p R U (ambient U e he) x) =
      TensorProduct.map LinearMap.id ((symmetry e (preserved U e he)).pull R R).toLinearMap
        (Affine.normFactors p R U x) := by
  rw [Affine.normFactors_symmetry,quotient_factor,linear_factor]
  rfl

end Stabilizer

end
end CommutingLifts.LieVertices.AffChar
