module
public import CommutingLifts.LieVerticesRelativeTripleAction
public import CommutingLifts.LieVerticesRelativeFixedAction

/-!
# The entire affine stabilizer in literal quotient and direction coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry Primal

namespace Affine

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] {G V W : Type} [Group G]
    [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V] [Module (ZMod p) W]

open scoped Flags.Flat.Shift

variable [Finite V] [Finite W]


open TensorProduct

abbrev Stabilizer (U : Submodule (ZMod p) V) :=
  (standard (ZMod p) V).Change (direction p U)

variable (U : Submodule (ZMod p) V) (g : Stabilizer p U)

omit [Finite V] in
theorem linear_support :
    (direction p U ⊔ (standard (ZMod p) V).axis).map
      (g.linear (into_plane p U)).e.toLinearMap =
      direction p U ⊔ (standard (ZMod p) V).axis := by
  rw [Submodule.map_sup,(g.linear (into_plane p U)).sub,g.axis]

def quotientSymmetry :=
  inducedSymmetry (lift_surjective p U.mkQ_surjective) rfl (lift_plane p U.mkQ)
    g.e g.sub g.plane

def linearSymmetry :=
  inducedSymmetry (snd_onto p) (snd_axis p) (snd_direction p U)
    (g.linear (into_plane p U)).e (g.axis (into_plane p U)) (linear_support p U g)

omit [Finite V] in
theorem quotient_time (x : ZMod p × (V ⧸ U)) :
    (induced (lift_surjective p U.mkQ_surjective) rfl g.e g.sub x).1 = x.1 := by
  obtain ⟨y,rfl⟩ := lift_surjective p U.mkQ_surjective x
  rw [← induced_at]
  exact g.time y

theorem projection_symmetry (a : (standard (ZMod p) V).smaller R (direction p U)) :
    projection p R U (g.low.pull R R a) =
      (quotientSymmetry p U g).pull R R (projection p R U a) :=
  descend_natural R (lift_surjective p U.mkQ_surjective) rfl (lift_plane p U.mkQ)
    g.e g.sub g.plane a

theorem linearFactor_symmetry (a : (standard (ZMod p) V).directions R (direction p U)) :
    linearFactor p R U ((g.direction (into_plane p U)).pull R R a) =
      (linearSymmetry p U g).pull R R (linearFactor p R U a) :=
  descend_natural R (snd_onto p) (snd_axis p) (snd_direction p U)
    (g.linear (into_plane p U)).e (g.axis (into_plane p U)) (linear_support p U g) a

theorem affineJoin_symmetry (x : M p R V) :
    affineJoin p R U (g.motion.pull R R x) =
      TensorProduct.congr ((quotientSymmetry p U g).pull R R) (g.high.pull R R)
        (affineJoin p R U x) :=
  joinThrough_natural R (lift_surjective p U.mkQ_surjective) rfl (lift_plane p U.mkQ)
    (into_plane p U) g.e g.sub g.plane x

end Affine

end
end CommutingLifts.LieVertices.Relative
