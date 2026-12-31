module
public import CommutingLifts.LieVerticesRelativeActualLine

/-!
# The scalar module at rank zero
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


section Empty

variable {P : Type} [Lattice P] [OrderBot P] [Geometry P] [Fintype P]
    {E Y : P} {A : Type} [AddCommGroup A] [Module R A]

def evalEmpty (h : E = Y) : top R A E Y ≃ₗ[R] A :=
  LinearEquiv.ofBijective { toFun f := f.val []
                            map_add' := fun _ _ => rfl
                            map_smul' := fun _ _ => rfl }
    (by subst Y; exact (emptyEquiv R A E).symm.bijective)

end Empty

def scalar (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (h : finrank (ZMod p) V = 0) : M p R V ≃ₗ[R] R :=
  evalEmpty R (congrArg toDual (Submodule.finrank_eq_zero.mp
    ((parameter p V).finrank_eq.symm.trans h)).symm)

theorem scalar_at (h : finrank (ZMod p) V = 0) (x : M p R V) :
    scalar p R V h x = x.val [] := rfl

theorem scalar_action (s : Flags.Flat.Shift G V) (h : finrank (ZMod p) V = 0)
    (g : G) (x : M p R V) : scalar p R V h (rep p R s g x) = scalar p R V h x := rfl

theorem scalar_move (s : Flags.Flat.Shift G V) (h : finrank (ZMod p) V = 0)
    (g : G) (x : M p R V) : rep p R s g x = x :=
  (scalar p R V h).injective (scalar_action p R s h g x)

theorem zero_quotient (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    finrank (ZMod p) (V ⧸ (⊤ : Submodule (ZMod p) V)) = 0 := by
  have h := Submodule.finrank_quotient_add_finrank (⊤ : Submodule (ZMod p) V)
  rw [finrank_top] at h
  omega

end Affine

end
end CommutingLifts.LieVertices.Relative
