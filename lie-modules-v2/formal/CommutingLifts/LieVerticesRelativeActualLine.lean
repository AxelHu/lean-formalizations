module
public import CommutingLifts.LieVerticesRelativeLabelQuotient
public import CommutingLifts.LieVerticesRelativeReindexSum

/-!
# The short exact affine sequence in M, with actual V/H labels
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


open Coordinates

@[instance_reducible] def labelIndex (U : Submodule (ZMod p) V) :
    Fintype (Labels p U) := Fintype.ofFinite _

def line (U : Submodule (ZMod p) V) (hu : finrank (ZMod p) U = 1) :
    M p R V →ₗ[R] (Labels p U → M p R (V ⧸ U)) :=
  (Coordinates.reindex (liftLabels p U) (projection p R U)).toLinearMap.comp
    ((standard (ZMod p) V).readCosets R (into_plane p U) ((direction_dim p U).trans hu))

theorem line_injective (U : Submodule (ZMod p) V) (hu : finrank (ZMod p) U = 1) :
    Function.Injective (line p R U hu) :=
  (Coordinates.reindex (liftLabels p U) (projection p R U)).injective.comp
    ((standard (ZMod p) V).cosets_injective R (into_plane p U) ((direction_dim p U).trans hu))

theorem line_surjective (U : Submodule (ZMod p) V) [Fintype (Labels p U)]
    (hu : finrank (ZMod p) U = 1) : Function.Surjective (total R (Labels p U) (M p R (V ⧸ U))) := by
  let := (standard (ZMod p) V).labelIndex (into_plane p U) ((direction_dim p U).trans hu)
  exact total_surjective (liftLabels p U) (projection p R U)
    ((standard (ZMod p) V).sumCosets_surjective R (into_plane p U) ((direction_dim p U).trans hu))

theorem line_exact (U : Submodule (ZMod p) V) [Fintype (Labels p U)]
    (hu : finrank (ZMod p) U = 1) :
    Function.Exact (line p R U hu) (total R (Labels p U) (M p R (V ⧸ U))) := by
  let := (standard (ZMod p) V).labelIndex (into_plane p U) ((direction_dim p U).trans hu)
  exact total_exact (liftLabels p U) (projection p R U)
    (i := (standard (ZMod p) V).readCosets R (into_plane p U) ((direction_dim p U).trans hu))
    ((standard (ZMod p) V).cosets_exact R (into_plane p U) ((direction_dim p U).trans hu))

theorem line_kernel (U : Submodule (ZMod p) V) [Fintype (Labels p U)]
    (hu : finrank (ZMod p) U = 1) (y : Labels p U → M p R (V ⧸ U)) :
    (∑ i, y i) = 0 ↔ ∃ x, line p R U hu x = y :=
  line_exact p R U hu y

theorem line_translation (U : Submodule (ZMod p) V) (hu : finrank (ZMod p) U = 1)
    (v : V) (x : M p R V) (c : Labels p U) :
    line p R U hu (translation p R v x) c =
      translation p R (U.mkQ v) (line p R U hu x (shiftLabel p U v c)) := by
  let m := standard (ZMod p) V
  let i := m.readCosets R (into_plane p U) ((direction_dim p U).trans hu)
  change projection p R U (i (translation p R v x) (liftLabels p U c)) =
    translation p R (U.mkQ v) (projection p R U (i x (liftLabels p U (shiftLabel p U v c))))
  rw [liftLabels_shift]
  exact (congrArg (projection p R U) (m.cosets_natural (into_plane p U)
    ((direction_dim p U).trans hu) (parameter p V v) x (liftLabels p U c))).trans
    (projection_move p R U v _)

theorem line_action (s : Flags.Flat.Shift G V) (U : Submodule (ZMod p) V)
    (hu : finrank (ZMod p) U = 1) (g : G) (x : M p R V)
    (H : Complements p U) (q : V ⧸ H.val) :
    line p R U hu (rep p R s g x) ⟨H,q⟩ =
      rep p R (pushShift p s U.mkQ) g
        (line p R U hu x ⟨H,q + H.val.mkQ (s.move g⁻¹)⟩) :=
  line_translation p R U hu (s.move g⁻¹) x ⟨H,q⟩

end Affine

end
end CommutingLifts.LieVertices.Relative
