module
public import CommutingLifts.LieVerticesRelativePointLabels

/-!
# The explicit rank-one map to the ordinary augmentation kernel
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

variable (s : Flags.Flat.Shift G V) (hs : Function.Bijective s.move)
    (h : finrank (ZMod p) V = 1)

def augmentation (hs : Function.Bijective s.move) (h : finrank (ZMod p) V = 1) :
    M p R V →ₗ[R] (G → R) :=
  (Coordinates.reindex (groupLabels p s hs)
    (scalar p R _ (zero_quotient p V))).toLinearMap.comp
      (line p R (full p V) ((finrank_top _ _).trans h))

theorem augmentation_injective (hs : Function.Bijective s.move) (h : finrank (ZMod p) V = 1) :
    Function.Injective (augmentation p R s hs h) :=
  (Coordinates.reindex (groupLabels p s hs)
    (scalar p R _ (zero_quotient p V))).injective.comp
      (line_injective p R (full p V) ((finrank_top _ _).trans h))

theorem augmentation_move (hs : Function.Bijective s.move) (h : finrank (ZMod p) V = 1)
    (g : G) (x : M p R V) (b : G) :
    augmentation p R s hs h (rep p R s g x) b = augmentation p R s hs h x (g⁻¹ * b) := by
  let i := line p R (full p V) ((finrank_top _ _).trans h)
  let w := scalar p R _ (zero_quotient p V)
  change w (i (translation p R (s.move g⁻¹) x) (groupLabels p s hs b)) =
    w (i x (groupLabels p s hs (g⁻¹*b)))
  dsimp only [i]
  rw [line_translation,groupLabels_shift]
  rfl

theorem augmentation_exact [Fintype G] (hs : Function.Bijective s.move) (h : finrank (ZMod p) V = 1)
    (y : G → R) : (∑ b, y b) = 0 ↔ ∃ x, augmentation p R s hs h x = y := by
  let := labelIndex p (full p V)
  exact total_exact (groupLabels p s hs) (scalar p R _ (zero_quotient p V))
    (line_exact p R (full p V) ((finrank_top _ _).trans h)) y

def augmentationEquiv [Fintype G] (hs : Function.Bijective s.move) (h : finrank (ZMod p) V = 1) :
    M p R V ≃ₗ[R] LinearMap.ker (total R G R) :=
  LinearEquiv.ofBijective
    ((augmentation p R s hs h).codRestrict _ (fun x =>
      (augmentation_exact p R s hs h _).mpr ⟨x,rfl⟩))
    ⟨fun _ _ he => augmentation_injective p R s hs h (congrArg Subtype.val he),
      fun y => by
        obtain ⟨x,hx⟩ := (augmentation_exact p R s hs h y.val).mp y.property
        exact ⟨x,Subtype.ext hx⟩⟩

end Affine

end
end CommutingLifts.LieVertices.Relative
