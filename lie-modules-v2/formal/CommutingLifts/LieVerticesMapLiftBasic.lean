module

public import CommutingLifts.LieVerticesSmithRank
public import Mathlib.RepresentationTheory.Basic

/-!
# Intertwiners and equivariant coefficient changes
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {R G A B : Type} [CommRing R] [Group G] [AddCommGroup A] [AddCommGroup B]

/-- Equivariant homomorphisms, with both group actions on the left. -/
def hom [Module R A] [Module R B] (ρ : Representation R G A) (σ : Representation R G B) :
    Submodule R (A →ₗ[R] B) where
  carrier := {u | ∀ g x, u (ρ g x) = σ g (u x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' := by
    intro u v hu hv g x
    rw [LinearMap.add_apply,LinearMap.add_apply,hu g x,hv g x,map_add]
  smul_mem' := by
    intro t u hu g x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hu g x,map_smul]

@[simp] theorem mem_hom [Module R A] [Module R B]
    {ρ : Representation R G A} {σ : Representation R G B} {u : A →ₗ[R] B} :
    u ∈ hom ρ σ ↔ ∀ g x, u (ρ g x) = σ g (u x) := Iff.rfl

variable {K : Type} [Field K] [Module K B]

structure Change (ρ : Representation ℤ G A) (σ : Representation K G B)
    (f : A →ₗ[ℤ] B) : Prop extends Extension K f where
  move : ∀ g x, f (ρ g x) = σ g (f x)

end
end CommutingLifts.LieVertices.MapLift
