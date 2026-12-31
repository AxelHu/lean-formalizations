module

public import CommutingLifts.LieVerticesSmithOrbitTrace
public import CommutingLifts.LieVerticesSmithDualNorm

/-!
# Maps involving a permuted basis are traces

An equivariant map out of a permuted basis is an equivariant
family of vectors. In the reverse direction its coordinate maps
form an equivariant family of covectors. Apply the same orbit
calculation to both families.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms

variable {R G M U X : Type} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [AddCommGroup U] [Module R U] (ρ : Representation R G M) (σ : Representation R G U)

theorem hom_fixed {f : M →ₗ[R] U} :
    f ∈ fixed (ρ.linHom σ) ↔ ∀ (g : G) (x : M), f (ρ g x) = σ g (f x) := by
  constructor
  · intro hf g x
    have h := LinearMap.congr_fun (hf g) (ρ g x)
    rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      ← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at h
    exact h.symm
  · intro h g
    apply LinearMap.ext
    intro x
    rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,h,
      ← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

variable [MulAction G X] [Fintype X] (b : Basis X R U)
    (hb : ∀ (g : G) (x : X), σ g (b x) = b (g • x))

include hb in
theorem coordinate_move (g : G) (x : X) (u : U) :
    b.equivFun (σ g u) x = b.equivFun u (g⁻¹ • x) := by
  have he : (b.coord x).comp (σ g) = b.coord (g⁻¹ • x) := by
    apply b.ext
    intro y
    change b.equivFun (σ g (b y)) x = b.equivFun (b y) (g⁻¹ • x)
    rw [hb,Basis.equivFun_self,Basis.equivFun_self]
    have h : g • y = x ↔ y = g⁻¹ • x := by
      constructor
      · intro e
        rw [← e,inv_smul_smul]
      · intro e
        rw [e,smul_inv_smul]
    simp only [h]
  exact LinearMap.congr_fun he _

variable [Fintype G]

omit [Fintype X] in
include hb in
theorem from_permutation_trace (h : Covered ρ) :
    fixed (σ.linHom ρ) ≤ (σ.linHom ρ).norm.range := by
  intro f hf
  have ht (g : G) (x : X) : f (b (g • x)) = ρ g (f (b x)) := by
    rw [← hb,(hom_fixed σ ρ).mp hf]
  obtain ⟨a,ha⟩ := family_lift ρ h (fun i => f (b i)) ht
  refine ⟨b.constr R a,b.ext ?_⟩
  intro i
  rw [norm_apply,LinearMap.sum_apply]
  simp only [Representation.linHom_apply,LinearMap.comp_apply,hb,Basis.constr_basis]
  exact ha i

include hb in
theorem to_permutation_trace (h : Covered ρ.dual) :
    fixed (ρ.linHom σ) ≤ (ρ.linHom σ).norm.range := by
  intro f hf
  let v (x : X) := (b.coord x).comp f
  have ht (g : G) (x : X) : v (g • x) = ρ.dual g (v x) := by
    apply LinearMap.ext
    intro y
    change b.equivFun (f y) (g • x) = b.equivFun (f (ρ g⁻¹ y)) x
    rw [(hom_fixed ρ σ).mp hf,coordinate_move σ b hb,inv_inv]
  obtain ⟨a,ha⟩ := family_lift ρ.dual h v ht
  let u := b.equivFun.symm.toLinearMap.comp (LinearMap.pi a)
  refine ⟨u,LinearMap.ext ?_⟩
  intro y
  apply b.equivFun.injective
  funext i
  rw [norm_apply,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  have he := LinearMap.congr_fun (ha i) y
  rw [familyTrace,LinearMap.sum_apply] at he
  refine Eq.trans (sum_congr rfl fun g _ => ?_) he
  rw [Representation.linHom_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    coordinate_move σ b hb]
  change b.equivFun (b.equivFun.symm (fun x => a x (ρ g⁻¹ y))) (g⁻¹ • i) = _
  rw [b.equivFun.apply_symm_apply]
  rfl

end
end CommutingLifts.LieVertices.Smith
