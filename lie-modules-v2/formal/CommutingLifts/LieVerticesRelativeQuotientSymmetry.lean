module
public import CommutingLifts.LieVerticesRelativeQuotientJoin

/-!
# Linear symmetries of both factors of a quotient join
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


def induced (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (e : V ≃ₗ[K] V) (hu : U.map e.toLinearMap = U) : W ≃ₗ[K] W :=
  let q := π.quotKerEquivOfSurjective h
  q.symm.trans ((Submodule.Quotient.equiv _ _ e (show (LinearMap.ker π).map e.toLinearMap =
    LinearMap.ker π by rw [hk,hu])).trans q)

theorem induced_at (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (e : V ≃ₗ[K] V) (hu : U.map e.toLinearMap = U) (v : V) :
    π (e v) = induced h hk e hu (π v) := by
  let q := π.quotKerEquivOfSurjective h
  let a := Submodule.Quotient.equiv _ _ e (show (LinearMap.ker π).map e.toLinearMap =
    LinearMap.ker π by rw [hk,hu])
  change π (e v) = q (a (q.symm (π v)))
  have he : q.symm (π v) = Submodule.Quotient.mk v := q.symm_apply_eq.mpr rfl
  rw [he]
  rfl

theorem induced_preserves (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (hd : D'.comap π = D) (e : V ≃ₗ[K] V) (hu : U.map e.toLinearMap = U)
    (he : D.map e.toLinearMap = D) :
    D'.map (induced h hk e hu).toLinearMap = D' := by
  apply Submodule.comap_injective_of_surjective h
  rw [← change_comap π e _ (induced_at h hk e hu),hd,he]

variable [FiniteDimensional K V] [FiniteDimensional K W]

def symmetry (e : V ≃ₗ[K] V) (he : D.map e.toLinearMap = D) :
    Motion (⊤ : Space K V) (toDual D) where
  perm := (Submodule.orderIsoMapComap e).dual
  preserve := dim_map _
  high := map_top _
  base := congrArg toDual he

def inducedSymmetry (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (hd : D'.comap π = D) (e : V ≃ₗ[K] V) (hu : U.map e.toLinearMap = U)
    (he : D.map e.toLinearMap = D) :
    Motion (⊤ : Space K W) (toDual D') :=
  symmetry (induced h hk e hu) (induced_preserves h hk hd e hu he)

variable [Fintype (Space K V)] [Fintype (Space K W)] (R : Type) [CommRing R]

theorem descend_natural (h : Function.Surjective π) (hk : LinearMap.ker π = U)
    (hd : D'.comap π = D) (e : V ≃ₗ[K] V) (hu : U.map e.toLinearMap = U)
    (he : D.map e.toLinearMap = D) (z : quotient R U D) :
    descend R h hk hd (((symmetry e he).lower (H := toDual U)
      (congrArg toDual hu)).pull R R z) =
      (inducedSymmetry h hk hd e hu he).pull R R (descend R h hk hd z) :=
  descend_action h hk hd ((symmetry e he).lower (H := toDual U) (congrArg toDual hu))
    (inducedSymmetry h hk hd e hu he) (fun x => congrArg toDual
    (change_comap π e _ (induced_at h hk e hu) (ofDual x))) R z

end Primal

end
end CommutingLifts.LieVertices.Relative
