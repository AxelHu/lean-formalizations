module

public import CommutingLifts.LieVerticesNormChangeRange

/-!
# Norm coverage gives an integral retraction
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R G T A : Type} [CommRing R] [Group G] [Fintype G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T)

/-- The norm with codomain restricted to a specified submodule. -/
def normInto (U : Submodule R A) (h : normSpace ρ φ ≤ U) : A →ₗ[R] U :=
  (Norms.sub ρ φ.ker).norm.codRestrict U (fun x => h ⟨x,rfl⟩)

@[simp] theorem normInto_apply (U : Submodule R A) (h : normSpace ρ φ ≤ U) (x : A) :
    (normInto ρ φ U h x).val = (Norms.sub ρ φ.ker).norm x := rfl

theorem normInto_surjective (U : Submodule R A) (h : normSpace ρ φ ≤ U)
    (hs : U ≤ normSpace ρ φ) : Function.Surjective (normInto ρ φ U h) := by
  intro y
  obtain ⟨x,hx⟩ := hs y.property
  exact ⟨x,Subtype.ext hx⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Free R A] [Module.Finite R A]

/-- The integral invariant lattice is a split submodule. Its projection
need not be equivariant and is used only for the scalar extension argument. -/
theorem fixed_retraction (h : invariants ρ φ ≤ normSpace ρ φ) :
    ∃ r : A →ₗ[R] invariants ρ φ, ∀ x : invariants ρ φ, r x.val = x := by
  obtain ⟨B,hB⟩ := Smith.norm_inverse (Norms.sub ρ φ.ker) h
  refine ⟨(normInto ρ φ _ (norm_le ρ φ)).comp B,?_⟩
  intro x
  apply Subtype.ext
  change (Norms.sub ρ φ.ker).norm (B x.val) = x.val
  obtain ⟨y,hy⟩ := h x.property
  rw [← hy]
  exact LinearMap.congr_fun hB y

end
end CommutingLifts.LieVertices.NormChange
