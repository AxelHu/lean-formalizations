module

public import CommutingLifts.LieVerticesHigherModular

/-!
# Acyclic direct summands and transport of group cohomology under isomorphism
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Model

variable (C : Model R G)

theorem acyclicRetract (ρ : Rep R G A) (σ : Rep R G M)
    (i : A →ₗ[R] M) (f : M →ₗ[R] A) (hi : Equivariant ρ σ i) (hf : Equivariant σ ρ f)
    (h : Function.LeftInverse f i) (ha : C.acyclic σ) : C.acyclic ρ := by
  intro n x hx
  obtain ⟨y,hy⟩ := ha n (post i x) (by rw [C.natural _ _ _ hi,hx,map_zero])
  refine ⟨post f y,?_⟩
  rw [C.natural _ _ _ hf,hy]
  exact funext fun j => h (x j)

variable {H : Type} [Group H] (φ : G ≃* H)

def pull (ρ : Rep R H A) : Rep R G A := ρ.comp φ.toMonoidHom

def along : Model R H where
  idx := C.idx
  empty := C.empty
  pt := C.pt
  unique := C.unique
  d ρ := C.d (pull φ ρ)
  square ρ := C.square (pull φ ρ)
  natural ρ σ f h := C.natural (pull φ ρ) (pull φ σ) f (fun g => h (φ g))
  start ρ x := (C.start _ x).trans ⟨fun h g => by
    obtain ⟨b,rfl⟩ := φ.surjective g
    exact h b,fun h g => h (φ g)⟩

theorem along_resolves (h : C.Resolves) : (C.along φ).Resolves := by
  intro A _ _
  let e := LinearEquiv.funCongrLeft R A φ.toEquiv
  apply C.acyclicRetract (pull φ (coind R H A)) (coind R G A)
    e.toLinearMap e.symm.toLinearMap _ _ e.left_inv (h A)
  · intro g x
    funext b
    change x (φ b * φ g) = x (φ (b*g))
    rw [map_mul]
  · intro g x
    funext b
    change x (φ.symm b * g) = x (φ.symm (b * φ g))
    rw [map_mul,φ.symm_apply_apply]

def changeGroup (φ : G ≃* H) (ρ : Rep R H A) (n : ℕ) :
    GroupH (pull φ ρ) n ≃ₗ[R] GroupH ρ n :=
  ((Standard.model R G).along φ).comparison
    ((Standard.model R G).along_resolves φ (Standard.resolves R G)) n ρ

end Model

end
end CommutingLifts.LieVertices.Higher
