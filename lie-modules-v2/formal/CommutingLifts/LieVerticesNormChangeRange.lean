module

public import CommutingLifts.LieVerticesIndFixedAction

/-!
# The actual kernel norm image as a stable submodule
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

/-- The actual kernel norm image, including in modular characteristic. -/
abbrev normSpace := (Norms.sub ρ φ.ker).norm.range

theorem norm_le : normSpace ρ φ ≤ invariants ρ φ := by
  rintro _ ⟨x,rfl⟩
  exact Smith.norm_fixed (Norms.sub ρ φ.ker) x

theorem norm_move (g : G) (x : A) :
    ρ g ((Norms.sub ρ φ.ker).norm x) = (Norms.sub ρ φ.ker).norm (ρ g x) := by
  rw [norm_apply,norm_apply,map_sum]
  let e := (MulAut.conjNormal (H := φ.ker) g).toEquiv
  refine Eq.trans ?_ (Equiv.sum_comp e (fun k : φ.ker => ρ k.val (ρ g x)))
  apply sum_congr rfl
  intro k _
  change ρ g (ρ k.val x) = ρ ((MulAut.conjNormal g) k).val (ρ g x)
  rw [MulAut.conjNormal_apply,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,inv_mul_cancel_right]

theorem norm_stable (g : G) (x : normSpace ρ φ) : ρ g x.val ∈ normSpace ρ φ := by
  obtain ⟨y,hy⟩ := x.property
  exact ⟨ρ g y,(norm_move ρ φ g y).symm.trans (congrArg (ρ g) hy)⟩

def normInclusion : normSpace ρ φ →ₗ[R] invariants ρ φ :=
  Submodule.inclusion (norm_le ρ φ)

@[simp] theorem normInclusion_apply (x : normSpace ρ φ) :
    (normInclusion ρ φ x).val = x.val := rfl

end
end CommutingLifts.LieVertices.NormChange
