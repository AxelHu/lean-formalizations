module
public import CommutingLifts.LieVerticesLocalDefectFibers

/-!
# The image rank defect for two field fibers of an actual endomorphism
-/

@[expose] public section

namespace CommutingLifts.LieVertices.LocalDefect
noncomputable section

open Finset
open scoped Classical

open Module TensorProduct

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R A] [Module.Free R A]
    (K k : Type) [Field K] [Field k] [Algebra R K] [Algebra R k]
    (hK : Function.Injective (algebraMap R K)) (F : Module.End R A)
    {π : R} {d : ℕ}

include hK in
/-- The torsion accounting takes place before scalar extension.  No nonvanishing
hypothesis on the parameter is required, including when d is zero. -/
theorem rank_fields (hπ : algebraMap R k π = 0)
    (e : Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π})) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank k (LinearMap.range (F.baseChange k)) + d := by
  have hg := dimension K F
  have hs := dimension k F
  rw [split_rank K,generic_rank K hK] at hg
  rw [split_rank k,special_rank k π hπ e] at hs
  omega

def zeroModel (ht : Submodule.torsion R (A ⧸ LinearMap.range F) = ⊥) :
    Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin 0 → R ⧸ Ideal.span {(0 : R)}) := by
  rw [ht]
  exact LinearEquiv.ofSubsingleton _ _

include hK in
theorem rank_zero (ht : Submodule.torsion R (A ⧸ LinearMap.range F) = ⊥) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank k (LinearMap.range (F.baseChange k)) :=
  rank_fields K k hK F (map_zero _) (zeroModel F ht)

include hK in
theorem compare_fields (hπ : algebraMap R k π = 0)
    (e : Submodule.torsion R (A ⧸ LinearMap.range F) ≃ₗ[R] (Fin d → R ⧸ Ideal.span {π}))
    (F' : Module.End R A) (he : F.baseChange k = F'.baseChange k)
    (ht : Submodule.torsion R (A ⧸ LinearMap.range F') = ⊥) :
    finrank K (LinearMap.range (F.baseChange K)) =
      finrank K (LinearMap.range (F'.baseChange K)) + d := by
  rw [rank_fields K k hK F hπ e,he,rank_zero K k hK F' ht]

end
end CommutingLifts.LieVertices.LocalDefect
