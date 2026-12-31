module

public import CommutingLifts.LieVerticesHigherFactor

/-!
# Putting a line in the kernel of any nontrivial character
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R G B : Type} [CommRing R] [IsDomain R] [CommGroup G]
    [CommGroup B] [Fintype B]

namespace Character

variable (χ : G × B →* Rˣ)

/-- In positive horizontal rank a change of coordinates makes the final
factor lie in the kernel. No character coordinates are input. -/
theorem normalize [Finite G] (hp : (Fintype.card B).Prime)
    (hg : ∀ g : G, g ^ Fintype.card B = 1) (j : B →* G) (f : G →* B)
    (hj : ∀ b, f (j b) = b) (hn : χ ≠ 1) :
    ∃ (τ : G →* Rˣ) (φ : G × B ≃* G × B), τ ≠ 1 ∧ ∀ x, χ (φ x) = τ x.1 := by
  by_cases h : vertical χ = 1
  · let τ := χ.comp (MonoidHom.inl G B)
    have he (x : G × B) : χ x = τ x.1 := by
      have hv : χ (1,x.2) = 1 := DFunLike.congr_fun h x.2
      change χ x = χ (x.1,1)
      rw [← mul_one (χ (x.1,1)),← hv,← map_mul]
      simp
    refine ⟨τ,MulEquiv.refl _,fun e => hn ?_,he⟩
    exact MonoidHom.ext fun x => (he x).trans (DFunLike.congr_fun e x.1)
  refine ⟨(vertical χ).comp f,Shear.rotate j f (horizontal χ hp hg h),?_,?_⟩
  · intro e
    apply h
    refine MonoidHom.ext fun b => ?_
    have he : vertical χ (f (j b)) = 1 := DFunLike.congr_fun e (j b)
    rwa [hj] at he
  exact fun x => rotate χ hp hg h j f hj x.1 x.2

end Character

end
end CommutingLifts.LieVertices.Higher
