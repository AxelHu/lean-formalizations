module

public import CommutingLifts.LieVerticesInduction
public import Mathlib.RepresentationTheory.Basic

/-!
# The input data and the two induced spaces
-/

@[expose] public section

namespace CommutingLifts.LieVertices.InducedCorner
noncomputable section

open Module Actual
open scoped TensorProduct
open scoped Classical

/-- A quotient with a chosen section, an extension of the coefficient representation,
and a splitting of a summand of the left regular representation. -/
structure Data (K : Type) [Field K] {G : Type} [Group G] (P H : Subgroup G)
    (S D T : Type) [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T] where
  le : P ≤ H
  π : H →* D
  ker : ∀ h : H, π h = 1 ↔ h.val ∈ P
  l : D → H
  lift_eq : ∀ d, π (l d) = d
  σ : Representation K H S
  extendsP : ∀ (p : P) (s : S), σ (Subgroup.inclusion le p) s = MonoidAlgebra.of K P p • s
  τ : Representation K D T
  i : T →ₗ[K] (D → K)
  j : (D → K) →ₗ[K] T
  split : ∀ t, j (i t) = t
  move_i : ∀ d t x, i (τ d t) x = i t (d⁻¹ * x)
  move_j : ∀ d w, j (fun x => w (d⁻¹ * x)) = τ d (j w)

namespace Data

variable {K G : Type} [Field K] [Group G] {P H : Subgroup G}
    {S D T : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K P) S]
    [IsScalarTower K (MonoidAlgebra K P) S] [Group D] [AddCommGroup T] [Module K T]
    (A : Data K P H S D T)

/-- The tensor product of the extension and the inflated summand. -/
abbrev tensorRep : Representation K H (S ⊗[K] T) := A.σ.tprod (A.τ.comp A.π)

theorem tensorRep_pure (h : H) (s : S) (t : T) :
    A.tensorRep h (s ⊗ₜ[K] t) = A.σ h s ⊗ₜ[K] A.τ (A.π h) t := by
  rw [tensorRep, Representation.tprod_apply, TensorProduct.map_tmul, MonoidHom.comp_apply]

/-- Evaluation in ordinary tensor coordinates. -/
def value (F : indSpace K H A.tensorRep.asModule) (g : G) : S ⊗[K] T :=
  A.tensorRep.asModuleEquiv (F.val g)

theorem value_mul (F : indSpace K H A.tensorRep.asModule) (g : G) (h : H) :
    A.value F (g * h.val) = A.tensorRep h⁻¹ (A.value F g) := by
  apply A.tensorRep.asModuleEquiv.symm.injective
  rw [Representation.asModuleEquiv_symm_map_rho]
  simp only [value, LinearEquiv.symm_apply_apply]
  exact F.property g h

theorem value_shift (z : G) (F : indSpace K H A.tensorRep.asModule) (g : G) :
    A.value (shift z F) g = A.value F (z⁻¹ * g) := rfl

theorem tensor_cancel (h : H) (u : S ⊗[K] T) :
    A.tensorRep h⁻¹ (A.tensorRep h u) = u := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

theorem sigma_cancel (h : H) (s : S) : A.σ h (A.σ h⁻¹ s) = s := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

theorem map_inclusion (p : P) : A.π (Subgroup.inclusion A.le p) = 1 :=
  (A.ker _).mpr p.property

end Data

end
end CommutingLifts.LieVertices.InducedCorner
