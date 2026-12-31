module
public import CommutingLifts.LieVerticesRelativeShearNaturality

/-!
# Equivariance of the literal norm factors and base change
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

def normTranslation (U : Submodule (ZMod p) V) (v : V) :
    LinearMap.range (norm p R U) →ₗ[R] LinearMap.range (norm p R U) :=
  letI := Fintype.ofFinite (direction p U)
  ((standard (ZMod p) V).translateChange (into_plane p U) (parameter p V v)).onImage
    (into_plane p U) R

theorem normTranslation_apply (U : Submodule (ZMod p) V) (v : V)
    (x : LinearMap.range (norm p R U)) :
    (normTranslation p R U v x).val = translation p R v x.val := rfl

theorem factor_action (U : Submodule (ZMod p) V) (v : V)
    (x : LinearMap.range (norm p R U)) :
    normFactors p R U (normTranslation p R U v x) =
      TensorProduct.congr (translation p R (U.mkQ v)) (LinearEquiv.refl R (relative R U))
        (normFactors p R U x) := by
  let := Fintype.ofFinite (direction p U)
  let m := standard (ZMod p) V
  let h := into_plane p U
  let w := parameter p V v
  change ↥(m.image R h) at x
  change factorsOnly p R U (m.invariantTensor R h ((m.translateChange h w).onImage h R x)) =
    TensorProduct.congr (translation p R (U.mkQ v)) (LinearEquiv.refl R (relative R U))
      (factorsOnly p R U (m.invariantTensor R h x))
  rw [m.translate_tensor R h w x]
  generalize m.invariantTensor R h x = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [factorsOnly,TensorProduct.congr_tmul,LinearEquiv.refl_apply]
    exact congrArg (fun k => k ⊗ₜ[R] linearFactor p R U b) (projection_move p R U v a)
  | add z t hz ht => rw [map_add,map_add,map_add,map_add,hz,ht]

theorem factor_rep (s : Flags.Flat.Shift G V) (U : Submodule (ZMod p) V) (g : G)
    (x : LinearMap.range (norm p R U)) :
    normFactors p R U (normTranslation p R U (s.move g⁻¹) x) =
      TensorProduct.map (rep p R (pushShift p s U.mkQ) g) (LinearMap.id (M := ↥(relative R U)))
        (normFactors p R U x) :=
  factor_action p R U _ x

def normBaseChange (U : Submodule (ZMod p) V) :
    R ⊗[ℤ] LinearMap.range (norm p ℤ U) ≃ₗ[R] LinearMap.range (norm p R U) :=
  letI := Fintype.ofFinite (direction p U)
  (standard (ZMod p) V).baseChange (into_plane p U) R

theorem normBaseChange_pure (U : Submodule (ZMod p) V) (r : R)
    (x : LinearMap.range (norm p ℤ U)) :
    (normBaseChange p R U (r ⊗ₜ[ℤ] x)).val = r • reduce p R V x.val := by
  let := Fintype.ofFinite (direction p U)
  apply Subtype.ext
  funext a
  have he := (standard (ZMod p) V).baseChange_pure (into_plane p U) r x a
  refine he.trans ?_
  change x.val.val a • r = r * (reduce p R V x.val).val a
  rw [reduce_at,zsmul_eq_mul,mul_comm]

end Affine

end
end CommutingLifts.LieVertices.Relative
