module

public import CommutingLifts.LieVerticesHigherShapiro

/-!
# Cohomology maps and transfer of an endomorphism identity
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G A M : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M]

namespace Model

variable (C : Model R G) {ρ : Rep R G A} {σ : Rep R G M}
    (i : A →ₗ[R] M) (n : ℕ)

def cycles (hi : Equivariant ρ σ i) :
    (C.window ρ n).cycles →ₗ[R] (C.window σ n).cycles :=
  ((post (I := C.idx (n+1)) i).comp (C.window ρ n).cycles.subtype).codRestrict _ fun x => by
    have hx : C.d ρ (n+1) x.val = 0 := x.property
    change C.d σ (n+1) (post i x.val) = 0
    exact (C.natural _ _ _ hi _ x.val).trans ((congrArg (post i) hx).trans (map_zero _))

def onGroup (hi : Equivariant ρ σ i) : C.H ρ n →ₗ[R] C.H σ n :=
  (C.window ρ n).boundaries.liftQ
    ((C.window σ n).proj.comp (C.cycles i n hi)) (by
      intro x hx
      apply ((C.window σ n).exact_iff _).mpr
      obtain ⟨y,hy⟩ : ∃ y, C.d ρ n y = x.val := hx
      exact ⟨post i y,(C.natural _ _ _ hi _ _).trans (congrArg (post i) hy)⟩)

theorem onGroup_proj (hi : Equivariant ρ σ i) (x : (C.window ρ n).cycles) :
    C.onGroup i n hi ((C.window ρ n).proj x) =
      (C.window σ n).proj (C.cycles i n hi x) := rfl

theorem onGroup_scale (hi : Equivariant ρ σ i)
    (f : M →ₗ[R] A) (hf : Equivariant σ ρ f) (r : R)
    (h : ∀ x, f (i x) = r • x) (x : C.H ρ n) :
    C.onGroup f n hf (C.onGroup i n hi x) = r • x := by
  obtain ⟨y,rfl⟩ := (C.window ρ n).rep x
  rw [onGroup_proj,onGroup_proj,← map_smul]
  exact congrArg (C.window ρ n).proj (Subtype.ext (funext fun j => h (y.val j)))

end Model

end
end CommutingLifts.LieVertices.Higher
