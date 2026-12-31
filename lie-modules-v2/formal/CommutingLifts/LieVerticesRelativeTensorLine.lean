module
public import CommutingLifts.LieVerticesRelativeActualBlocks

/-!
# The exact tensor sequence with actual quotient modules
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

variable (U : Submodule (ZMod p) V)

abbrev middle := (H : Complements p U) → block p R H

variable [(H : Complements p U) → Fintype (V ⧸ H.val)]

def flatten : middle p R U ≃ₗ[R] (Labels p U → M p R (V ⧸ U)) :=
  (LinearEquiv.piCongrRight (fun H : Complements p U => unpack p R H)).trans
    (LinearEquiv.piCurry R (fun H : Complements p U => fun _ : V ⧸ H.val =>
      M p R (V ⧸ U))).symm

def tensorLine (hu : finrank (ZMod p) U = 1) :
    M p R V →ₗ[R] middle p R U :=
  (flatten p R U).symm.toLinearMap.comp (line p R U hu)

theorem tensorLine_injective (hu : finrank (ZMod p) U = 1) :
    Function.Injective (tensorLine p R U hu) :=
  (flatten p R U).symm.injective.comp (line_injective p R U hu)

theorem tensorLine_read (hu : finrank (ZMod p) U = 1) (x : M p R V)
    (H : Complements p U) (q : V ⧸ H.val) :
    unpack p R H (tensorLine p R U hu x H) q = line p R U hu x ⟨H,q⟩ :=
  congrFun ((flatten p R U).apply_symm_apply (line p R U hu x)) ⟨H,q⟩

theorem tensorLine_action (hu : finrank (ZMod p) U = 1) (s : Flags.Flat.Shift G V)
    (g : G) (x : M p R V) (H : Complements p U) :
    tensorLine p R U hu (rep p R s g x) H =
      tensorMove p R H (s.move g⁻¹) (tensorLine p R U hu x H) := by
  apply (unpack p R H).injective
  funext q
  rw [unpack_action,tensorLine_read,tensorLine_read]
  exact line_action p R s U hu g x H q

variable [Fintype (Complements p U)]

theorem tensor_sum (y : middle p R U) :
    ∑ H, augmentBlock p R H (y H) = ∑ c, flatten p R U y c :=
  (Fintype.sum_sigma (flatten p R U y)).symm

theorem tensorLine_exact (hu : finrank (ZMod p) U = 1) (y : middle p R U) :
    (∑ H, augmentBlock p R H (y H)) = 0 ↔ ∃ x, tensorLine p R U hu x = y := by
  rw [tensor_sum,line_kernel p R U hu]
  exact exists_congr fun _ => (LinearEquiv.symm_apply_eq (flatten p R U)).symm

theorem tensorAug_surjective (hu : finrank (ZMod p) U = 1) (a : M p R (V ⧸ U)) :
    ∃ y : middle p R U, ∑ H, augmentBlock p R H (y H) = a := by
  obtain ⟨f,hf⟩ := line_surjective p R U hu a
  refine ⟨(flatten p R U).symm f,?_⟩
  rw [tensor_sum,LinearEquiv.apply_symm_apply]
  exact hf

end Affine

end
end CommutingLifts.LieVertices.Relative
