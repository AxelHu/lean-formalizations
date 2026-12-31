module

public import CommutingLifts.LieVerticesHigherAugmentation

/-!
# Transporting an actual coefficient kernel to a cochain fibre
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

variable {K : Type} [AddCommGroup K] [Module R K]

theorem exact_post {J : Type} {i : K →ₗ[R] M} {a : M →ₗ[R] A}
    (he : ∀ x, a x = 0 ↔ ∃ z, i z = x) (y : J → M) :
    post a y = 0 ↔ ∃ z, post i z = y := by
  constructor
  · intro hy
    choose z hz using fun j => (he _).mp (congrFun hy j)
    exact ⟨z,funext hz⟩
  rintro ⟨z,rfl⟩
  exact funext fun j => (he _).mpr ⟨z j,rfl⟩

theorem post_onto {J : Type} {a : M →ₗ[R] A} (h : Function.Surjective a) :
    Function.Surjective (post (I := J) a) := by
  intro y
  choose z hz using fun j => h (y j)
  exact ⟨z,funext hz⟩

namespace Model

variable (C : Model R G) {κ : Rep R G K} {σ : Rep R G M}
    {i : K →ₗ[R] M} {a : M →ₗ[R] A}

def kernelIso (n : ℕ) {B : Window R} (f : Arrow (C.window σ (n+1)) B)
    (hi : Function.Injective i) (hm : Equivariant κ σ i)
    (he : ∀ x, a x = 0 ↔ ∃ z, i z = x)
    (hl : ∀ x, f.l x = 0 ↔ post a x = 0)
    (hr : ∀ x, f.m x = 0 ↔ post a x = 0) :
    C.H κ (n+1) ≃ₗ[R] f.kernel.H := by
  let k : (C.idx (n+2) → K) →ₗ[R] LinearMap.ker f.m :=
    (post i).codRestrict _ fun x => (hr _).mpr ((exact_post he _).mpr ⟨x,rfl⟩)
  refine (C.window κ (n+1)).byMap f.kernel k ?_ ?_ ?_
  · intro x hx
    change C.d σ (n+2) (post i x) = 0
    exact (C.natural κ σ i hm (n+2) x).trans ((congrArg (post i) hx).trans (map_zero _))
  · intro y hy
    obtain ⟨x,hx⟩ := (exact_post he y.val).mp ((hr y.val).mp y.property)
    refine ⟨x,0,?_,?_⟩
    · apply post_injective hi
      exact (C.natural κ σ i hm (n+2) x).symm.trans
        ((congrArg (C.d σ (n+2)) hx).trans hy |>.trans (map_zero _).symm)
    rw [map_zero,add_zero]
    exact Subtype.ext hx
  intro x _
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := (exact_post he y.val).mp ((hl y.val).mp y.property)
    exact ⟨z,post_injective hi ((C.natural κ σ i hm (n+1) z).symm.trans
      ((congrArg (C.d σ (n+1)) hz).trans (congrArg Subtype.val hy)))⟩
  rintro ⟨z,rfl⟩
  have hz : f.l (post i z) = 0 := (hl _).mpr ((exact_post he _).mpr ⟨z,rfl⟩)
  exact ⟨⟨_,hz⟩,Subtype.ext (C.natural κ σ i hm (n+1) z)⟩

end Model

end
end CommutingLifts.LieVertices.Higher
