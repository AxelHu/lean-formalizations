module

public import CommutingLifts.LieVerticesHigherCoefficientMap

/-!
# Separating the coefficient summands
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G I A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- Coordinate form of a representation decomposition. No cohomology
or decomposition of its cycles or boundaries is part of the data. -/
structure Components (ρ : Rep R G A) (σ : ∀ i, Rep R G (N i)) where
  e : A ≃ₗ[R] ((i : I) → N i)
  move : ∀ g x i, e (ρ g x) i = σ i g (e x i)

namespace Components

variable {ρ : Rep R G A} {σ : ∀ i, Rep R G (N i)} (D : Components ρ σ)

def coord (i : I) : A →ₗ[R] N i := (LinearMap.proj i).comp D.e.toLinearMap

theorem equivariant (i : I) : Equivariant ρ (σ i) (D.coord i) := fun g x => D.move g x i

def assemble {J : Type} (x : ∀ i, J → N i) (j : J) := D.e.symm (fun i => x i j)

theorem recover {J : Type} (x : ∀ i, J → N i) (i : I) :
    post (D.coord i) (D.assemble x) = x i :=
  funext fun j => congrFun (D.e.apply_symm_apply (fun i => x i j)) i

theorem joint {J : Type} {x y : J → A}
    (h : ∀ i, post (D.coord i) x = post (D.coord i) y) : x = y :=
  funext fun j => D.e.injective (funext fun i => congrFun (h i) j)

variable (C : Model R G) (n : ℕ)

def readMap : (C.window ρ n).cycles →ₗ[R] (∀ i, C.H (σ i) n) :=
  LinearMap.pi fun i =>
    (C.window (σ i) n).proj.comp (C.cycles (D.coord i) n (D.equivariant i))

end Components

end
end CommutingLifts.LieVertices.Higher
