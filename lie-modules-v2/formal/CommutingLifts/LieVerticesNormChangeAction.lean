module

public import CommutingLifts.LieVerticesNormChangeRange

/-!
# The quotient action on the kernel norm image
-/

@[expose] public section

namespace CommutingLifts.LieVertices.NormChange
noncomputable section

open Finset Module Norms Smith IndFixed
open scoped Classical

attribute [local instance] MapLift.tower

variable {R G T A : Type} [CommRing R] [Group G] [Fintype G] [Group T]
    [AddCommGroup A] [Module R A] (ρ : Representation R G A)
    (φ : G →* T) (hφ : Function.Surjective φ)

/-- The quotient acts on the norm image itself, which may be a proper
submodule of the full invariant space over the target ring. -/
def normDeflate : Representation R T (normSpace ρ φ) where
  toFun t := {
    toFun x := ⟨ρ (IndFixed.lift φ hφ t) x.val,norm_stable ρ φ _ _⟩
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_smul' _ _ := Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (norm_le ρ φ x.property)
      (⟨_,MonoidHom.mem_ker.mpr (lift_eq φ hφ 1)⟩ : φ.ker)
  map_mul' t u := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ (IndFixed.lift φ hφ (t*u)) x.val =
      ρ (IndFixed.lift φ hφ t) (ρ (IndFixed.lift φ hφ u) x.val)
    rw [← mul_apply_eq_comp,← map_mul]
    apply fixed_congr ρ φ (normInclusion ρ φ x)
    rw [map_mul,lift_eq,lift_eq,lift_eq]

@[simp] theorem normDeflate_move (g : G) (x : normSpace ρ φ) :
    (normDeflate ρ φ hφ (φ g) x).val = ρ g x.val :=
  fixed_congr ρ φ (normInclusion ρ φ x) (lift_eq φ hφ _)

theorem normInclusion_move (t : T) (x : normSpace ρ φ) :
    normInclusion ρ φ (normDeflate ρ φ hφ t x) =
      deflate ρ φ hφ t (normInclusion ρ φ x) := rfl

theorem normDeflate_norm (g : G) (x : A) :
    (normDeflate ρ φ hφ (φ g)
      ⟨(Norms.sub ρ φ.ker).norm x,⟨x,rfl⟩⟩).val = (Norms.sub ρ φ.ker).norm (ρ g x) :=
  (normDeflate_move ρ φ hφ g _).trans (norm_move ρ φ g x)

end
end CommutingLifts.LieVertices.NormChange
