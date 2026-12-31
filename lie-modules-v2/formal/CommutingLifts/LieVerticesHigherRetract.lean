module

public import CommutingLifts.LieVerticesHigherCommonFactors

/-!
# Split coefficient inclusions and transfer through Shapiro
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R M U V N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N]

structure Retract (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] where
  i : M →ₗ[R] N
  r : N →ₗ[R] M
  left : ∀ x, r (i x) = x

namespace Retract

def refl : Retract R M M := ⟨.id,.id,fun _ => rfl⟩

def after (a : Retract R M N) (b : Retract R N U) : Retract R M U :=
  ⟨b.i.comp a.i,a.r.comp b.r,fun x => (congrArg a.r (b.left _)).trans (a.left x)⟩

def transport (a : Retract R M N) (e : N ≃ₗ[R] U) : Retract R M U :=
  a.after ⟨e.toLinearMap,e.symm.toLinearMap,e.left_inv⟩

def ofUnit (i : M →ₗ[R] N) (r : N →ₗ[R] M) (u : R)
    (h : IsUnit u) (hk : ∀ x, r (i x) = u • x) : Retract R M N where
  i := i
  r := ((↑h.unit⁻¹ : R) • r)
  left x := by
    rw [LinearMap.smul_apply,hk,smul_smul]
    exact (congrArg (· • x) h.unit.inv_val).trans (one_smul _ x)

theorem injective (a : Retract R M N) : Function.Injective a.i :=
  Function.LeftInverse.injective a.left

end Retract

variable {G : Type} [Group G] {ρ : Rep R G M} {σ : Rep R G N}

def coefficientRetract (i : M →ₗ[R] N) (r : N →ₗ[R] M)
    (hi : Equivariant ρ σ i) (hr : Equivariant σ ρ r)
    (u : R) (hu : IsUnit u) (h : ∀ x, r (i x) = u • x) (n : ℕ) :
    Retract R (GroupH ρ n) (GroupH σ n) :=
  let C := Standard.model R G
  .ofUnit (C.onGroup i n hi) (C.onGroup r n hr) u hu (C.onGroup_scale i n hi r hr u h)

end
end CommutingLifts.LieVertices.Higher
