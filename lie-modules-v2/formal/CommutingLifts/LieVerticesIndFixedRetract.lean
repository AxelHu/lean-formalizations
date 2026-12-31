module

public import CommutingLifts.LieVerticesIndFixedNormalise

/-!
# Splitting through a subgroup which maps onto the quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.IndFixed
noncomputable section

open Finset Module Norms
open scoped Classical

/-- A retraction with separate witnesses for the two intertwining relations. -/
structure Retract {R T A B : Type} [CommRing R] [Group T] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (τ : Representation R T A) (σ : Representation R T B) where
  ins : A →ₗ[R] B
  ret : B →ₗ[R] A
  hi : ins ∈ MapLift.hom τ σ
  hr : ret ∈ MapLift.hom σ τ
  hs : ∀ x, ret (ins x) = x

variable {R G T A : Type} [CommRing R] [Group G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)
    (S : Subgroup G) (hs : Function.Surjective (φ.comp S.subtype))
    (hu : IsUnit (S.relIndex φ.ker : R))

/-- Passing through a surjective subgroup loses no summand of the quotient
module when the relative index in the kernel is a unit. -/
def retract : Retract (deflate ρ φ hφ)
    (deflate (Norms.sub ρ S) (φ.comp S.subtype) hs) where
  ins := ins ρ φ S
  ret := ret ρ φ S hs hu
  hi := ins_move ρ φ hφ S hs
  hr := ret_move ρ φ hφ S hs hu
  hs := ret_ins ρ φ S hs hu

end
end CommutingLifts.LieVertices.IndFixed
