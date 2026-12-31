module

public import CommutingLifts.LieVerticesHigherInitial

/-!
# Comparison with standard cohomology by explicit dimension shifts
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

def stepIso (h : C.Resolves) (ρ : Rep R G A) (n : ℕ) :
    C.H (shift ρ) (n+1) ≃ₗ[R] C.H ρ (n+2) := by
  refine (C.window (shift ρ) (n+1)).byMap (C.window ρ (n+2)) (C.connect (n+1))
    (fun _ hx => C.connect_closed ρ hx) (fun _ hy => C.connect_onto ρ h hy) ?_
  intro x hx
  refine (C.connect_exact ρ hx).trans ?_
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := h A n y hy
    exact ⟨post (erase ρ) z,(C.lift_erase ρ _ z).trans (congrArg (post (erase ρ)) hz)⟩
  rintro ⟨z,rfl⟩
  refine ⟨C.d (coind R G A) (n+1) (post (extend R) z),C.square _ _ _,?_⟩
  rw [← C.lift_erase]
  exact congrArg (C.d (shift ρ) (n+1)) (post_extend ρ z)

/-- Every resolving model computes the same cohomology as the normalized
cochains of the standard coinduced resolution, in all degrees. -/
def comparison (h : C.Resolves) : ∀ n {A : Type} [AddCommGroup A] [Module R A]
    (ρ : Rep R G A), C.H ρ n ≃ₗ[R] (Standard.model R G).H ρ n
  | 0, _, _, _, ρ => (C.degreeZero ρ).symm.trans ((Standard.model R G).degreeZero ρ)
  | 1, _, _, _, ρ => (C.degreeOne ρ h).symm.trans
      ((Standard.model R G).degreeOne ρ (Standard.resolves R G))
  | n+2, _, _, _, ρ =>
    (C.stepIso h ρ n).symm.trans
      ((comparison h (n+1) (shift ρ)).trans
        ((Standard.model R G).stepIso (Standard.resolves R G) ρ n))

end Model

/-- Cohomology from the normalized coinduced resolution A → Map(G,A) → ⋯.
The nth term after taking invariants is the nth cosyzygy before coinduction. -/
abbrev GroupH (ρ : Rep R G A) (n : ℕ) := (Standard.model R G).H ρ n

end
end CommutingLifts.LieVertices.Higher
