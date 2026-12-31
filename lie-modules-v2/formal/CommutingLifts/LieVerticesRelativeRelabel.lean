module
public import CommutingLifts.LieVerticesRelativeProject
public import CommutingLifts.LieVerticesRelativeExtensionMap

/-!
# Naturality for changes of vector coordinates and actual affine quotients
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


theorem translate_comap (f : V →ₗ[ZMod p] W) (v : V)
    (x : Space (ZMod p) (ZMod p × W)) :
    ((moves p V).move (parameter p V v)).perm (toDual ((ofDual x).comap (liftMap p f))) =
      toDual ((ofDual (((moves p W).move (parameter p W (f v))).perm x)).comap (liftMap p f)) := by
  apply congrArg toDual
  exact change_comap (liftMap p f)
    ((standard (ZMod p) V).tau le_rfl (parameter p V v))
    ((standard (ZMod p) W).tau le_rfl (parameter p W (f v)))
    (by
      rintro ⟨t,w⟩
      apply Prod.ext
      · rfl
      · change f (w + t • v) = f w + t • f v
        rw [map_add,map_smul]) (ofDual x)

theorem projection_move (U : Submodule (ZMod p) V) (v : V)
    (a : (standard (ZMod p) V).smaller R (direction p U)) :
    projection p R U ((((moves p V).move (parameter p V v)).lower
      ((standard (ZMod p) V).stable (into_plane p U) (parameter p V v))).pull R R a) =
    ((moves p (V ⧸ U)).move (parameter p _ (U.mkQ v))).pull R R (projection p R U a) :=
  descend_action (lift_surjective p U.mkQ_surjective) rfl (lift_plane p U.mkQ)
    (((moves p V).move (parameter p V v)).lower
      ((standard (ZMod p) V).stable (into_plane p U) (parameter p V v)))
    ((moves p (V ⧸ U)).move (parameter p _ (U.mkQ v)))
    (translate_comap p U.mkQ v) R a

theorem rename_action (s : Flags.Flat.Shift G V) (t : Flags.Flat.Shift G W)
    (e : V ≃ₗ[ZMod p] W) (he : ∀ g, e (s.move g) = t.move g) (g : G) (a : M p R V) :
    rename p R e (rep p R s g a) = rep p R t g (rename p R e a) := by
  apply Subtype.ext
  funext b
  let u := fun x : Space (ZMod p) (ZMod p × W) => toDual ((ofDual x).comap (liftMap p e.toLinearMap))
  change a.val ( ((b.map u).map ((moves p V).move (parameter p V (s.move g⁻¹))).perm)) =
    a.val ((b.map ((moves p W).move (parameter p W (t.move g⁻¹))).perm).map u)
  rw [← he,List.map_map,List.map_map]
  exact congrArg a.val (List.map_congr_left fun x _ => translate_comap p e.toLinearMap _ x)

theorem rename_reduce (e : V ≃ₗ[ZMod p] W) (a : M p ℤ V) :
    rename p R e (reduce p R V a) = reduce p R W (rename p ℤ e a) := rfl

theorem rename_identity (a : M p R V) : rename p R (LinearEquiv.refl _ V) a = a := by
  apply Subtype.ext
  funext b
  change a.val (b.map fun x => toDual ((ofDual x).comap
    (liftMap p (LinearEquiv.refl _ V).toLinearMap))) = a.val b
  exact congrArg a.val (map_fixed fun _ _ => rfl)

theorem rename_comp {Z : Type} [AddCommGroup Z] [Module (ZMod p) Z] [Finite Z]
    (e : V ≃ₗ[ZMod p] W) (f : W ≃ₗ[ZMod p] Z) (a : M p R V) :
    rename p R (e.trans f) a = rename p R f (rename p R e a) := by
  apply Subtype.ext
  funext b
  change a.val (b.map fun x => toDual ((ofDual x).comap (liftMap p (e.trans f).toLinearMap))) =
    a.val ((b.map fun x => toDual ((ofDual x).comap (liftMap p f.toLinearMap))).map
      fun x => toDual ((ofDual x).comap (liftMap p e.toLinearMap)))
  rw [List.map_map]
  rfl

end Affine

end
end CommutingLifts.LieVertices.Relative
