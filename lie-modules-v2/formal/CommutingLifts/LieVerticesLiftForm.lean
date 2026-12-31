module
public import CommutingLifts.LieVerticesLiftOrbit

/-!
# Localization of the stable integral form and compatibility with scalar change
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith MapLift
namespace Descent

attribute [local instance] MapLift.tower zp_charZero

variable {G A : Type} [Group G] {p : ℕ} [Fact p.Prime] [AddCommGroup A]
    [Module (Zp p) A] [Free (Zp p) A] [Module.Finite (Zp p) A]
    (ρ : Representation (Zp p) G A)

instance form : IsLocalizedModule (primeIdeal p).primeCompl (lattice ρ).subtype where
  map_units u := by
    have h := (IsLocalization.map_units (Zp p) u).map (Algebra.lsmul ℤ (Zp p) A)
    let j : End (Zp p) A →+* End ℤ A :=
      { toFun := fun a => a.restrictScalars ℤ
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl }
    have he : j (Algebra.lsmul ℤ (Zp p) A (algebraMap ℤ (Zp p) u.val)) =
        algebraMap ℤ (End ℤ A) u.val := by
      apply LinearMap.ext
      intro x
      exact IsScalarTower.algebraMap_smul (Zp p) u.val x
    rw [← he]
    exact h.map j
  surj x := by
    obtain ⟨u,hu⟩ := clear ρ x
    exact ⟨(⟨_,hu⟩,u),rfl⟩
  exists_of_eq e := ⟨1,congrArg (fun z => (1 : (primeIdeal p).primeCompl) • z) (Subtype.ext e)⟩

variable {S V : Type} [Field S] [Algebra (Zp p) S] [AddCommGroup V] [Module S V]
    [Module (Zp p) V] [IsScalarTower (Zp p) S V] {f : A →ₗ[Zp p] V}
    {σ : Representation S G V}

/-- Only the usual base change and equivariance enter here. -/
structure Fiber (ρ : Representation (Zp p) G A) (σ : Representation S G V)
    (f : A →ₗ[Zp p] V) : Prop where
  base : IsBaseChange S f
  move : ∀ g x, f (ρ g x) = σ g (f x)

theorem Fiber.integer [Fintype G] (h : Fiber ρ σ f) :
    Change (integral ρ) σ ((f.restrictScalars ℤ).comp (lattice ρ).subtype) where
  toExtension := NormChange.field_extension
    ((NormChange.localized_base p (lattice ρ).subtype).comp h.base)
  move g x := h.move g x.val

variable {B : Type} [AddCommGroup B] [Module (Zp p) B] [Free (Zp p) B]
    [Module.Finite (Zp p) B] {τ : Representation (Zp p) G B}

def liftMap (u : lattice ρ →ₗ[ℤ] lattice τ) : A →ₗ[Zp p] B :=
  localMap (p := p) (lattice ρ).subtype (lattice τ).subtype u

omit [Module.Finite (Zp p) A] [Module.Finite (Zp p) B] in
theorem lift_at (u : lattice ρ →ₗ[ℤ] lattice τ) (x : lattice ρ) :
    liftMap ρ u x.val = (u x).val := localMap_apply (p := p) _ _ u x

omit [Module.Finite (Zp p) A] [Module.Finite (Zp p) B] in
theorem lift_hom {u : lattice ρ →ₗ[ℤ] lattice τ} (h : u ∈ hom (integral ρ) (integral τ)) :
    liftMap ρ u ∈ hom ρ τ := by
  intro g x
  have he : (liftMap ρ u).comp (ρ g) = (τ g).comp (liftMap ρ u) := by
    apply (NormChange.localized_base p (lattice ρ).subtype).algHom_ext
    intro y
    change liftMap ρ u (integral ρ g y).val = τ g (liftMap ρ u y.val)
    rw [lift_at,lift_at,h g y,integral_at]
  exact LinearMap.congr_fun he x

end Descent

end LieVertices

end
end CommutingLifts
