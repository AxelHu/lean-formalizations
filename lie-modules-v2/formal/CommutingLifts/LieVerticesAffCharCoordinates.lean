module
public import CommutingLifts.LieVerticesAffCharSpectrum

/-!
# A quotient character in augmentation coordinates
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


abbrev eig (ρ : Representation R G V) (χ : G →* Rˣ) := fixed (twist ρ χ)

abbrev byKernel (ρ : Representation R G V) (χ : G →* Rˣ) := fixed (sub ρ χ.ker)

theorem eig_le : eig ρ χ ≤ byKernel ρ χ := by
  intro x hx k
  change ρ k.val x = x
  rw [(fixed_twist ρ χ x).mp hx,show χ k.val = 1 from k.property,Units.val_one,one_smul]

def restrict (ρ : Representation R G V) (χ : G →* Rˣ) : eig ρ χ →ₗ[R] byKernel ρ χ :=
  Submodule.inclusion eig_le

def act (ρ : Representation R G V) (χ : G →* Rˣ) (g : G) :
    byKernel ρ χ →ₗ[R] byKernel ρ χ :=
  ((ρ g).comp (byKernel ρ χ).subtype).codRestrict _ (by
    intro x k
    have h : g⁻¹ * k.val * g ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show χ k.val = 1 from k.property,
        mul_one,inv_mul_cancel]
    have he : ρ (g⁻¹ * k.val * g) x.val = x.val := x.property ⟨_,h⟩
    change ρ k.val (ρ g x.val) = ρ g x.val
    conv => rhs; rw [← he,← mul_apply_eq_comp,← map_mul,← mul_assoc,mul_inv_cancel_left,
      map_mul,mul_apply_eq_comp])

theorem act_at (ρ : Representation R G V) (χ : G →* Rˣ) (g : G) (x : byKernel ρ χ) :
    (act ρ χ g x).val = ρ g x.val := rfl

theorem act_eig (x : eig ρ χ) (g : G) :
    act ρ χ g (restrict ρ χ x) = (χ g : R) • restrict ρ χ x :=
  Subtype.ext ((fixed_twist ρ χ x.val).mp x.property g)

variable [Fintype G]

/-- The quotient regular representation on coefficients, with the trivial
summand removed by the equation that the sum of all coefficients is zero. -/
structure Chart (ρ : Representation R G V) (χ : G →* Rˣ)
    (A : Type) [AddCommGroup A] [Module R A] where
  read : byKernel ρ χ →ₗ[R] (G ⧸ χ.ker → A)
  injective : Function.Injective read
  total (x : byKernel ρ χ) : ∑ c, read x c = 0
  lift (u : G ⧸ χ.ker → A) : ∑ c, u c = 0 → ∃ x, read x = u
  action (g : G) (x : byKernel ρ χ) (c : G ⧸ χ.ker) :
    read (act ρ χ g x) c = read x ((g : G ⧸ χ.ker)⁻¹ * c)

namespace Chart

variable (d : Chart ρ χ A)

def value : eig ρ χ →ₗ[R] A := (LinearMap.proj 1).comp (d.read.comp (restrict ρ χ))

theorem value_at (x : eig ρ χ) : d.value x = d.read (restrict ρ χ x) 1 := rfl

theorem coordinates (x : eig ρ χ) (c : G ⧸ χ.ker) :
    d.read (restrict ρ χ x) c = (↑((QuotientGroup.kerLift χ c)⁻¹) : R) • d.value x := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c
  have he := d.action g⁻¹ (restrict ρ χ x) 1
  rw [act_eig,map_smul,Pi.smul_apply,map_inv,QuotientGroup.mk_inv,inv_inv,mul_one] at he
  rw [QuotientGroup.kerLift_mk]
  exact he.symm

theorem value_injective : Function.Injective d.value := by
  intro x y he
  apply Subtype.ext
  suffices restrict ρ χ x = restrict ρ χ y from congrArg (fun z : byKernel ρ χ => z.val) this
  apply d.injective
  funext c
  rw [coordinates,coordinates,he]

end Chart

end
end CommutingLifts.LieVertices.AffChar
