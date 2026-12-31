module
public import CommutingLifts.LieVerticesRelativeDescend

/-!
# The join in literal quotient coordinates
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

open Module Submodule OrderDual Geometry

namespace Primal

variable {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]


open scoped TensorProduct

variable [Fintype (Space K V)] {U D : Submodule K V}

omit [FiniteDimensional K V] [Fintype (Space K V)] in
theorem lift_quotient (h : U ≤ D) : (D.map U.mkQ).comap U.mkQ = D := by
  rw [Submodule.comap_map_eq,U.ker_mkQ,sup_eq_left.mpr h]

def joinQuotient (R : Type) [CommRing R] [Fintype (Space K (V ⧸ U))] (h : U ≤ D) :
    relative R D ≃ₗ[R] (relative R (D.map U.mkQ)) ⊗[R] (relative R U) :=
  (joinPrimal R h).trans
    (TensorProduct.congr (descend R U.mkQ_surjective U.ker_mkQ (lift_quotient h))
      (LinearEquiv.refl R _))

variable [Fintype (Space K W)]

omit [FiniteDimensional K V] [FiniteDimensional K W]
    [Fintype (Space K V)] [Fintype (Space K W)] in
theorem change_comap (π : V →ₗ[K] W) (e : V ≃ₗ[K] V) (f : W ≃ₗ[K] W)
    (he : ∀ x, π (e x) = f (π x)) (X : Submodule K W) :
    (X.comap π).map e.toLinearMap = (X.map f.toLinearMap).comap π := by
  ext x
  have hh : π (e.symm x) = f.symm (π x) := by
    apply f.injective
    rw [← he,e.apply_symm_apply,f.apply_symm_apply]
  rw [Submodule.mem_map_equiv,Submodule.mem_comap,Submodule.mem_comap,
    Submodule.mem_map_equiv,hh]

theorem descend_action {π : V →ₗ[K] W} {D' : Submodule K W}
    (h : Function.Surjective π) (hk : LinearMap.ker π = U) (hd : D'.comap π = D)
    (mv : Motion (toDual U) (toDual D)) (mw : Motion (⊤ : Space K W) (toDual D'))
    (hπ : ∀ x : Space K W, mv.perm (toDual ((ofDual x).comap π)) =
      toDual ((ofDual (mw.perm x)).comap π))
    (R : Type) [CommRing R] (a : quotient R U D) :
    descend R h hk hd (mv.pull R R a) = mw.pull R R (descend R h hk hd a) := by
  apply Subtype.ext
  funext s
  change a.val ((s.map (fun x => toDual ((ofDual x).comap π))).map mv.perm) =
    a.val ((s.map mw.perm).map fun x => toDual ((ofDual x).comap π))
  rw [List.map_map,List.map_map]
  exact congrArg a.val (List.map_congr_left fun x _ => hπ x)

end Primal

end
end CommutingLifts.LieVertices.Relative
