module

public import CommutingLifts.LieVerticesMapLiftChange
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Localization on products and dependent powers of free modules
-/

@[expose] public section

namespace CommutingLifts.LieVertices.MapLift
noncomputable section

open Finset Module Smith
open scoped Classical

variable {A B Al Bl : Type} [AddCommGroup A] [AddCommGroup B]
    {p : ℕ} [Fact p.Prime] [AddCommGroup Al] [AddCommGroup Bl]
    [Module (Zp p) Al] [Module (Zp p) Bl]
    (i : A →ₗ[ℤ] Al) (j : B →ₗ[ℤ] Bl)
    [IsLocalizedModule (primeIdeal p).primeCompl i]

theorem local_transport (e : A ≃ₗ[ℤ] B) (d : Al ≃ₗ[Zp p] Bl)
    (h : ∀ x, j (e x) = d (i x)) : IsLocalizedModule (primeIdeal p).primeCompl j := by
  have he : j = (d.restrictScalars ℤ).toLinearMap.comp (i.comp e.symm.toLinearMap) := by
    apply LinearMap.ext
    intro y
    change j y = d (i (e.symm y))
    rw [← h,LinearEquiv.apply_symm_apply]
  rw [he]
  exact IsLocalizedModule.of_linearEquiv _ _ _

theorem local_prod [Free ℤ A] [Free ℤ B]
    [IsLocalizedModule (primeIdeal p).primeCompl j] :
    IsLocalizedModule (primeIdeal p).primeCompl (i.prodMap j) := by
  let a := Free.chooseBasis ℤ A
  let b := Free.chooseBasis ℤ B
  apply local_of_basis _ (a.prod b) ((localBasis (p := p) i a).prod (localBasis (p := p) j b))
  rintro (u|v)
  · simp [Basis.prod_apply]
  · simp [Basis.prod_apply]

theorem local_pi {ι : Type} [Fintype ι] {M N : ι → Type}
    [∀ a, AddCommGroup (M a)] [∀ a, AddCommGroup (N a)]
    [∀ a, Free ℤ (M a)] [∀ a, Module (Zp p) (N a)]
    (f : ∀ a, M a →ₗ[ℤ] N a) [∀ a, IsLocalizedModule (primeIdeal p).primeCompl (f a)] :
    IsLocalizedModule (primeIdeal p).primeCompl (LinearMap.piMap f) := by
  let b := fun a => Free.chooseBasis ℤ (M a)
  apply local_of_basis _ (Pi.basis b) (Pi.basis (fun a => localBasis (p := p) (f a) (b a)))
  rintro ⟨u,v⟩
  rw [Pi.basis_apply,Pi.basis_apply,localBasis_apply]
  funext a
  change Pi.single u (f u (b u v)) a = f a (Pi.single u (b u v) a)
  by_cases h : a = u
  · subst a
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

end
end CommutingLifts.LieVertices.MapLift
