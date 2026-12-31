module
public import CommutingLifts.LieVerticesAffCharCoordinates
public import CommutingLifts.LieVerticesHigherCharacter

/-!
# Evaluation at the identity identifies the complete character lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.AffChar
noncomputable section

open Finset
open scoped Classical

open Norms

variable {G R : Type} [Group G] [CommRing R]
    {V A : Type} [AddCommGroup V] [AddCommGroup A] [Module R V] [Module R A]
    {ρ : Representation R G V} {χ : G →* Rˣ}

variable [Fintype G]

namespace Chart

variable (d : Chart ρ χ A)


theorem eigen_of_coefficients (x : byKernel ρ χ) (a : A)
    (hx : ∀ c, d.read x c = (↑((QuotientGroup.kerLift χ c)⁻¹) : R) • a) :
    x.val ∈ eig ρ χ := by
  apply (fixed_twist ρ χ x.val).mpr
  intro g
  suffices act ρ χ g x = (χ g : R) • x from
    congrArg (fun y : byKernel ρ χ => y.val) this
  apply d.injective
  funext c
  rw [d.action,map_smul,Pi.smul_apply,hx,hx,map_mul,map_inv,
    QuotientGroup.kerLift_mk,mul_inv_rev,inv_inv,Units.val_mul,smul_smul,mul_comm]

variable [IsDomain R]

theorem value_surjective (g : G) (hg : χ g ≠ 1) : Function.Surjective d.value := by
  intro a
  let ψ := QuotientGroup.kerLift χ
  have hn : ψ (g : G ⧸ χ.ker) ≠ 1 := by rwa [show ψ (g : G ⧸ χ.ker) = χ g from rfl]
  have he : (∑ c, (↑((ψ c)⁻¹) : R)) = 0 := by
    have h := Equiv.sum_comp (Equiv.inv (G ⧸ χ.ker)) (fun c => (ψ c : R))
    simp only [Equiv.inv_apply,map_inv] at h
    exact h.trans (Higher.Character.sum_zero ψ _ hn)
  obtain ⟨x,hx⟩ := d.lift (fun c => (↑((ψ c)⁻¹) : R) • a)
    (by rw [← sum_smul,he,zero_smul])
  let y : eig ρ χ := ⟨x.val,d.eigen_of_coefficients x a (fun c => congrFun hx c)⟩
  refine ⟨y,?_⟩
  change d.read x 1 = a
  simp only [hx,map_one,inv_one,Units.val_one,one_smul]

def eigen (g : G) (hg : χ g ≠ 1) : eig ρ χ ≃ₗ[R] A :=
  LinearEquiv.ofBijective d.value ⟨d.value_injective,d.value_surjective g hg⟩

theorem eigen_at (g : G) (hg : χ g ≠ 1) (x : eig ρ χ) :
    d.eigen g hg x = d.read (restrict ρ χ x) 1 := rfl

end Chart

end
end CommutingLifts.LieVertices.AffChar
