module
public import CommutingLifts.LieVerticesTateFactors
public import CommutingLifts.LieVerticesHigherMonomial

/-!
# Stable maps from a monomial action are controlled by the stabilizer characters.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module MulAction Higher Norms
namespace TransferZero

variable {R G M V X : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] [MulAction G X]
    {ρ : Rep R G M} (b : Monomial ρ X) (σ : Rep R G V)

theorem move (g : G) (x : X) (f : M →ₗ[R] V) :
    ρ.linHom σ g f (b.basis (g • x)) =
      (↑((b.c g x)⁻¹) : R) • σ g (f (b.basis x)) := by
  have h : ρ g⁻¹ (b.basis (g • x)) = (↑((b.c g x)⁻¹) : R) • b.basis x := by
    rw [b.move,inv_smul_smul]
    have hc := b.c_mul g⁻¹ g x
    rw [inv_mul_cancel,b.c_one] at hc
    rw [eq_inv_of_mul_eq_one_left hc.symm]
  rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,h,map_smul,map_smul]

def fibres : Fibres (M := M →ₗ[R] V) (ρ.linHom σ)
    (fun x : X => twist (sub σ (stabilizer G x)) (b.character x)) where
  e := (b.basis.constr R).symm
  depends g x v w h := by
    simp only [Basis.constr_symm_apply] at h ⊢
    rw [move,move,h]
  stable x h v := by
    have he := move b σ h.val x v
    rw [mem_stabilizer_iff.mp h.property] at he
    exact he

variable [Fintype G] {q : R}

theorem induced_of {P : Subgroup G} {τ : Rep R P V} (h : HasFactors q q (Tate τ)) :
    HasFactors q q (Tate (act τ)) := by
  have e := shapiro τ (1 : G →* Rˣ)
  change Tate (twist (act τ) 1) ≃ₗ[R] Tate (twist τ 1) at e
  rw [untwisted,untwisted] at e
  exact h.ofEquiv e

theorem from_points [Finite X]
    (h : ∀ x, HasFactors q q (Tate (twist (sub σ (stabilizer G x)) (b.character x)))) :
    HasFactors q q (Tate (M := M →ₗ[R] V) (ρ.linHom σ)) := by
  apply family (fibres b σ).components
  intro i
  exact induced_of (h i.out)

end TransferZero

end LieVertices

end
end CommutingLifts
