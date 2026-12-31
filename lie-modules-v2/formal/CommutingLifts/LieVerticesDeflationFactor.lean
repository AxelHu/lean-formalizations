module
public import CommutingLifts.LieVerticesDeflationColumns

/-!
# Equivariant norm coordinates over any coefficient ring and fixed coordinates when p is regular.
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

variable {U : Submodule (ZMod p) V} (e : (V ⧸ U) ≃ₗ[ZMod p] W)

abbrev copies (p : ℕ) [Fact p.Prime] (V W : Type) [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] :=
  Fin (amount p (finrank (ZMod p) V) (finrank (ZMod p) W))

def split : LinearMap.range (Affine.norm p R U) ≃ₗ[R] (copies p V W → Affine.M p R W) :=
  ((Affine.normFactors p R U).trans
    (columns R U _ e.finrank_eq)).trans
    (LinearEquiv.piCongrRight fun _ => Affine.rename p R e)

theorem split_action (s : Shift G V) (t : Shift G W)
    (he : ∀ g, e (U.mkQ (s.move g)) = t.move g)
    (g : G) (x : LinearMap.range (Affine.norm p R U)) (i : copies p V W) :
    split R e (Affine.normTranslation p R U (s.move g⁻¹) x) i =
      Affine.rep p R t g (split R e x i) := by
  have eq := Affine.rename_action p R (Affine.pushShift p s U.mkQ) t e he g
  let c := columns R U (Affine.M p R (V ⧸ U)) e.finrank_eq
  change Affine.rename p R e (c (Affine.normFactors p R U
    (Affine.normTranslation p R U (s.move g⁻¹) x)) i) =
    Affine.rep p R t g (Affine.rename p R e (c (Affine.normFactors p R U x) i))
  rw [Affine.factor_rep,← eq]
  exact congrArg (Affine.rename p R e) (natural R U _ e.finrank_eq _ _ _)

def takeFixed (hp : ∀ x : R, (p : R) * x = 0 → x = 0) :
    Affine.fixed p R U ≃ₗ[R] (copies p V W → Affine.M p R W) :=
  (LinearEquiv.ofEq _ _ (Affine.regular_fixed p R hp U).symm).trans (split R e)

theorem takeFixed_action (hp : ∀ x : R, (p : R) * x = 0 → x = 0)
    (s : Shift G V) (t : Shift G W) (he : ∀ g, e (U.mkQ (s.move g)) = t.move g)
    (g : G) (x : Affine.fixed p R U) (i : copies p V W) :
    takeFixed R e hp (Affine.fixedRep p R U s g x) i =
      Affine.rep p R t g (takeFixed R e hp x i) := by
  let z := LinearEquiv.ofEq _ _ (Affine.regular_fixed p R hp U).symm
  have h : z (Affine.fixedRep p R U s g x) =
      Affine.normTranslation p R U (s.move g⁻¹) (z x) := by
    apply Subtype.ext
    rw [Affine.normTranslation_apply]
    unfold z
    rw [Affine.value_eq,Affine.value_eq]
    rfl
  exact (congrArg (fun y => split R e y i) h).trans (split_action R e s t he g (z x) i)

end Deflation

end LieVertices

end
end CommutingLifts
