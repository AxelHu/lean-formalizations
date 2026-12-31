module
public import CommutingLifts.LieVerticesRelativeFilling

/-!
# The first isomorphism theorem restricted to a submodule
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Relative
noncomputable section

open Finset
open scoped Classical

variable {A B R : Type} [AddCommGroup A] [CommRing R] [Module R A] [AddCommGroup B] [Module R B]

abbrev Subquotient (S N : Submodule R A) := ↥S ⧸ N.comap S.subtype

def quotientOnto (S N : Submodule R A) (f : S →ₗ[R] B)
    (he : ∀ a : S, a.val ∈ N ↔ f a = 0) (hs : Function.Surjective f) :
    Subquotient S N ≃ₗ[R] B :=
  ((N.comap S.subtype).quotEquivOfEq (LinearMap.ker f)
    (Submodule.ext he)).trans (f.quotKerEquivOfSurjective hs)

theorem quotientOnto_apply (S N : Submodule R A) (f : S →ₗ[R] B)
    (he : ∀ a : S, a.val ∈ N ↔ f a = 0) (hs : Function.Surjective f) (a : S) :
    quotientOnto S N f he hs (Submodule.Quotient.mk a) = f a := by
  rw [quotientOnto,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end
end CommutingLifts.LieVertices.Relative
