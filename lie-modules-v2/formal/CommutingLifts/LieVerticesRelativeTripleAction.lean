module
public import CommutingLifts.LieVerticesRelativeQuotientSymmetry

/-!
# The relative building join intertwines actual induced symmetries of the quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open OrderDual Submodule

namespace Primal

variable {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    {U D : Submodule K V} {D' : Submodule K W} {π : V →ₗ[K] W}


open TensorProduct

variable [FiniteDimensional K V] [FiniteDimensional K W] [Fintype (Space K V)]
    (R : Type) [CommRing R]

def joinThrough [Fintype (Space K W)] (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (hd : D'.comap π = D) (hu : U ≤ D) :
    relative R D ≃ₗ[R] relative R D' ⊗[R] relative R U :=
  (joinPrimal R hu).trans (TensorProduct.congr (descend R h hk hd) (LinearEquiv.refl R _))

theorem joinThrough_natural [Fintype (Space K W)] (h : Function.Surjective π)
    (hk : LinearMap.ker π = U) (hd : D'.comap π = D) (hu : U ≤ D) (e : V ≃ₗ[K] V)
    (h₁ : U.map e.toLinearMap = U) (h₂ : D.map e.toLinearMap = D) (f : relative R D) :
    joinThrough R h hk hd hu ((symmetry e h₂).pull R R f) =
      TensorProduct.congr ((inducedSymmetry h hk hd e h₁ h₂).pull R R)
        ((symmetry e h₁).pull R R) (joinThrough R h hk hd hu f) := by
  have hm : (symmetry e h₂).perm (toDual U) = toDual U := congrArg toDual h₁
  simp only [joinThrough,LinearEquiv.trans_apply,joinPrimal]
  rw [(symmetry e h₂).join_tensor_natural hm]
  generalize joinTensor R (show toDual D ≤ toDual U from hu) le_top f = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    simp only [TensorProduct.congr_tmul,LinearEquiv.refl_apply]
    exact congrArg (fun x => x ⊗ₜ[R] (symmetry e h₁).pull R R b)
      (descend_natural R h hk hd e h₁ h₂ a)

theorem joinQuotient_natural [Fintype (Space K (V ⧸ U))] (hu : U ≤ D)
    (e : V ≃ₗ[K] V) (h₁ : U.map e.toLinearMap = U) (h₂ : D.map e.toLinearMap = D)
    (f : relative R D) :
    joinQuotient R hu ((symmetry e h₂).pull R R f) =
      TensorProduct.congr ((inducedSymmetry U.mkQ_surjective U.ker_mkQ
        (lift_quotient hu) e h₁ h₂).pull R R) ((symmetry e h₁).pull R R) (joinQuotient R hu f) :=
  joinThrough_natural R U.mkQ_surjective U.ker_mkQ (lift_quotient hu) hu e h₁ h₂ f

end Primal

end
end CommutingLifts.LieVertices.Relative
