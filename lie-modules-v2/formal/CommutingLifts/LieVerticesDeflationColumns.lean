module
public import CommutingLifts.LieVerticesRelativeBuildings
public import CommutingLifts.LieVerticesSingleBounded

/-!
# The relative building supplies exactly the translation-trivial multiplicity factor.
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

def amount (p b r : ℕ) := ∏ j ∈ Ico r b, (p^j - 1)

def basis (U : Submodule (ZMod p) V) :
    Frame (⊤ : Space (ZMod p) V) (OrderDual.toDual U) :=
  Classical.choice (Frame.exists_frame le_top)

variable {r : ℕ} (U : Submodule (ZMod p) V)

theorem count (h : finrank (ZMod p) (V ⧸ U) = r) :
    Fintype.card (basis U).Index = amount p (finrank (ZMod p) V) r := by
  have hd := U.finrank_quotient_add_finrank
  rw [h] at hd
  have eq : finrank (ZMod p) V - finrank (ZMod p) U = r := by omega
  rw [← frame_rank ℤ (basis U)]
  change finrank ℤ (relative ℤ U) = _
  rw [relative_rank,ZMod.card,eq]
  rfl

def positions (h : finrank (ZMod p) (V ⧸ U) = r) :
    relative R U ≃ₗ[R] (Fin (amount p (finrank (ZMod p) V) r) → R) :=
  ((basis U).coords R R).trans
    (LinearEquiv.funCongrLeft R R (Fintype.equivFinOfCardEq (count U h)).symm)

variable (A : Type) [AddCommGroup A] [Module R A]
    (h : finrank (ZMod p) (V ⧸ U) = r)

def columns (h : finrank (ZMod p) (V ⧸ U) = r) :
    A ⊗[R] relative R U ≃ₗ[R] (Fin (amount p (finrank (ZMod p) V) r) → A) :=
  (TensorProduct.congr (LinearEquiv.refl R A) (positions R U h)).trans
    (TensorProduct.piScalarRight R R _ _)

theorem pure (x : A) (y : relative R U) :
    columns R U A h (x ⊗ₜ[R] y) = fun i => positions R U h y i • x := by
  rw [columns,LinearEquiv.trans_apply,TensorProduct.congr_tmul,LinearEquiv.refl_apply,
    TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]

theorem natural (f : A →ₗ[R] A) (x : A ⊗[R] relative R U) (i) :
    columns R U A h (TensorProduct.map f LinearMap.id x) i = f (columns R U A h x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => rw [TensorProduct.map_tmul,LinearMap.id_apply,pure,pure,map_smul]
  | add x y hx hy => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,map_add,hx,hy]

end Deflation

end LieVertices

end
end CommutingLifts
