module
public import CommutingLifts.LieVerticesGreenFlatAction

/-!
# A genuine extension of the affine source and its conjugacy isomorphisms.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Equiv Flags FlagAction Actual MulAction
open scoped Flags.Symmetry
open Flags.Partition Flags.Partition.Normal
namespace Green

variable {X : Type} {P : Subgroup (Perm X)} {p : ℕ} [Fact p.Prime]
    (h : Source.Elementary P p) (B : Grid P X)
variable [Fintype X] [Fintype (Perm X)] (K : Type) [Field K]

open scoped Flags.Flat

def port {F D R K : Type} [Group F] [Group D] [Field K] [AddCommGroup R] [Module K R]
    (ρ : Representation K F R) (π : Representation K D R) :
    Representation K D ρ.asModule :=
  ρ.asModuleEquiv.symm.conjRingEquiv.toRingHom.toMonoidHom.comp π

theorem port_at {F D R K : Type} [Group F] [Group D] [Field K] [AddCommGroup R] [Module K R]
    (ρ : Representation K F R) (π : Representation K D R) (g : D) (u : F)
    (he : π g = ρ u) (v : ρ.asModule) :
    port ρ π g v = MonoidAlgebra.of K F u • v := by
  change ρ.asModuleEquiv.symm (π g (ρ.asModuleEquiv v)) = _
  rw [he,Representation.asModuleEquiv_symm_map_rho,LinearEquiv.symm_apply_apply]

def extension : Representation K B.H (h.affine K) :=
  letI := h.abelian
  letI := h.vector
  letI := flatOrder h B
  port (h.rep K) (Symmetry.chains K (AffineSubspace (ZMod p) (Additive P)) B.H)

theorem restrict_ext (u : P) (v : h.affine K) :
    extension h B K (Subgroup.inclusion B.le_H u) v = MonoidAlgebra.of K P u • v := by
  let := h.abelian
  let := h.vector
  let := flatOrder h B
  let := h.action.symmetry (ZMod p)
  have hh := same_chains K _ _ (flat_left h B u)
  exact port_at (h.rep K) _ _ _ hh v

omit [Fintype X] [Fintype (Perm X)] in
theorem lift_conjugation (x : NormGroup P) (u : P) :
    B.l (P.normalizerMonoidHom x,1) *
      Subgroup.inclusion B.le_H (InducedCorner.conjugateP le_rfl x u) =
      Subgroup.inclusion B.le_H u * B.l (P.normalizerMonoidHom x,1) := by
  let g := B.l (P.normalizerMonoidHom x,1)
  let v := InducedCorner.conjugateP (N := NormGroup P) le_rfl x u
  have h₁ : P.normalizerMonoidHom (B.ι g) = P.normalizerMonoidHom x :=
    B.linear_lift B _ _
  have h₂ : P.normalizerMonoidHom x v = u := by
    apply Subtype.ext
    change x.val * (x.val⁻¹ * u.val * x.val) * x.val⁻¹ = u.val
    rw [← mul_assoc, mul_inv_cancel_left,mul_inv_cancel_right]
  have h₃ := congrArg Subtype.val ((DFunLike.congr_fun h₁ v).trans h₂)
  change g.val * v.val * g.val⁻¹ = u.val at h₃
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp h₃)

omit [Fintype X] [Fintype (Perm X)] in
theorem stable_of {G : Type} [Group G] {U L : Subgroup G}
    {S : Type} [AddCommGroup S] [Module K S] [Module (MonoidAlgebra K U) S]
    [IsScalarTower K (MonoidAlgebra K U) S] (j : U ≤ L) (ρ : Representation K L S)
    (extendsU : ∀ u : U, ∀ v, ρ (Subgroup.inclusion j u) v = MonoidAlgebra.of K U u • v)
    (conj : ∀ x : NormGroup U, ∃ g : L, ∀ u : U,
      g * Subgroup.inclusion j (InducedCorner.conjugateP le_rfl x u) =
        Subgroup.inclusion j u * g) :
    InducedCorner.ConjugacyStable K S (N := NormGroup U) le_rfl := by
  intro x
  obtain ⟨g,hg⟩ := conj x
  let e : S ≃ₗ[K] S := {
    toLinearMap := ρ g
    invFun := ρ g⁻¹
    left_inv := fun v => by change ρ g⁻¹ (ρ g v) = v; rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
    right_inv := fun v => by change ρ g (ρ g⁻¹ v) = v; rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl }
  refine ⟨e,fun u v => ?_⟩
  change ρ g _ = MonoidAlgebra.of K U u • ρ g v
  rw [← extendsU,← extendsU,← mul_apply_eq_comp,← mul_apply_eq_comp,
    ← map_mul,← map_mul,hg]

include B in
theorem stable : InducedCorner.ConjugacyStable K (h.affine K) (N := NormGroup P) le_rfl := by
  exact stable_of K B.le_H (extension h B K) (restrict_ext h B K)
    (fun x => ⟨_,lift_conjugation B x⟩)

end Green

end LieVertices

end
end CommutingLifts
