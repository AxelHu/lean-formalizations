module

public import CommutingLifts.LieVerticesHigherFactors
public import CommutingLifts.LieVerticesHigherLocalEnd

/-!
# Eliminating local cyclic factors from arbitrary retracts
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

/-- Every direct summand has the indicated two-factor form. -/
def StableFactors (p q : R) (V : Type) [AddCommGroup V] [Module R V] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], Retract R M V → HasFactors p q M

namespace StableFactors

variable {p q : R}

theorem empty [Subsingleton V] : StableFactors p q V := by
  intro M _ _ a
  let : Subsingleton M := a.injective.subsingleton
  exact HasFactors.empty

theorem ofEquiv (h : StableFactors p q V) (e : U ≃ₗ[R] V) : StableFactors p q U :=
  fun _ _ _ a => h _ (a.transport e)

theorem prepend (h : StableFactors p q V)
    (hu : HasFactors p q U) (he : LocalEnd R U) : StableFactors p q (U × V) := by
  intro M _ _ a
  rcases he a.corner with hk|hk
  · exact (hu.product (h _ (a.tail hk))).ofEquiv (a.keep hk)
  exact h _ (a.discard hk)

theorem prependMany (h : StableFactors p q V)
    (hu : HasFactors p q U) (he : LocalEnd R U) (m : ℕ) :
    StableFactors p q ((Fin m → U) × V) := by
  induction m with
  | zero => exact h.ofEquiv LinearEquiv.uniqueProd
  | succ n ih =>
    rw [add_comm n]
    let e := (Powers.plus R U 1 n).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.funUnique (Fin 1) R U) (LinearEquiv.refl R _))
    exact StableFactors.ofEquiv (prepend ih hu he)
      ((LinearEquiv.prodCongr e (LinearEquiv.refl R V)).trans
        (LinearEquiv.prodAssoc R _ _ _))

end StableFactors

end
end CommutingLifts.LieVertices.Higher
