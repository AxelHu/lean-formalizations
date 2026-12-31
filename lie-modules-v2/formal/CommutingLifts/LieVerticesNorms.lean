module
public import CommutingLifts.LieVerticesCosets
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Norms, twists, restriction and transfer for the zeroth Tate quotient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Norms

open Module

variable {G R M : Type} [Group G] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : Representation R G M) (P : Subgroup G)

/-- The representation whose ordinary norm is the weighted norm. -/
def twist (χ : G →* Rˣ) : Representation R G M where
  toFun g := (↑((χ g)⁻¹) : R) • ρ g
  map_one' := by simp
  map_mul' g h := by
    ext x
    simp only [map_mul, mul_inv_rev, Units.val_mul, LinearMap.smul_apply,
      mul_apply_eq_comp, map_smul, smul_smul, mul_comm]

def fixed : Submodule R M where
  carrier := {x | ∀ g : G, ρ g x = x}
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  zero_mem' _ := map_zero _
  smul_mem' r x hx g := by rw [map_smul, hx g]

theorem fixed_twist (χ : G →* Rˣ) (x : M) :
    x ∈ fixed (twist ρ χ) ↔ ∀ g : G, ρ g x = (χ g : R) • x := by
  constructor
  · intro hx g
    have h : (↑((χ g)⁻¹) : R) • ρ g x = x := hx g
    simpa [smul_smul] using (congrArg (fun z : M => (χ g : R) • z) h)
  · intro hx g
    change (↑((χ g)⁻¹) : R) • ρ g x = x
    rw [hx g, smul_smul]
    simp

abbrev sub : Representation R P M := ρ.comp P.subtype

def decompose (P : Subgroup G) : ((G ⧸ P) × P) ≃ G where
  toFun t := rep t.1 * t.2.val
  invFun g := (g, ⟨(rep (g : G ⧸ P))⁻¹ * g, QuotientGroup.eq.mp (rep_mk _)⟩)
  left_inv := by
    rintro ⟨q,x⟩
    have he : ((rep q * x.val : G) : G ⧸ P) = q := by
      calc
        _ = ((rep q : G) : G ⧸ P) := by
          apply Eq.symm
          apply QuotientGroup.eq.mpr
          simp
        _ = q := rep_mk _
    simp only [he, inv_mul_cancel_left]
  right_inv g := mul_inv_cancel_left _ _

variable [Fintype G]

theorem norm_apply (x : M) : ρ.norm x = ∑ g : G, ρ g x := by
  simp [Representation.norm, LinearMap.sum_apply]

theorem sum_cosets (f : G → M) : (∑ g, f g) = ∑ q : G ⧸ P, ∑ h : P, f (rep q * h.val) := by
  rw [← Equiv.sum_comp (decompose P) f, Fintype.sum_prod_type]
  rfl

theorem norm_cosets (x : M) : ρ.norm x =
    ∑ q : G ⧸ P, ρ (rep q) ((sub ρ P).norm x) := by
  rw [norm_apply, sum_cosets P, norm_apply]
  simp only [map_sum, sub, MonoidHom.comp_apply, map_mul, mul_apply_eq_comp]
  rfl

theorem maps_to_norm (x : M) : ρ.norm x ∈ LinearMap.range (sub ρ P).norm := by
  let v := ∑ q : G ⧸ P, ρ (rep q)⁻¹ x
  refine ⟨v, ?_⟩
  have h := sum_cosets P (fun g => ρ g⁻¹ x)
  have hi : (∑ g, ρ g⁻¹ x) = ∑ g, ρ g x :=
    Equiv.sum_comp (Equiv.inv G) (fun g => ρ g x)
  rw [hi] at h
  unfold v
  rw [norm_apply ρ, h, norm_apply]
  simp only [map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [sub, MonoidHom.comp_apply, Subgroup.coe_subtype, mul_inv_rev, map_mul,
    mul_apply_eq_comp]
  exact (Equiv.sum_comp (Equiv.inv P) (fun h : P => ρ h.val (ρ (rep q)⁻¹ x))).symm

theorem index_lifts {x z : M} (hx : x ∈ fixed ρ) (hz : (sub ρ P).norm z = x) :
    ρ.norm z = P.index • x := by
  rw [norm_cosets ρ P, hz, P.index_eq_card, Nat.card_eq_fintype_card]
  simp [show ∀ g : G, ρ g x = x from hx]

def incl : fixed ρ →ₗ[R] fixed (sub ρ P) :=
  Submodule.inclusion fun _ hx g => hx g.val

omit [Fintype G] in
theorem transport (x : fixed (sub ρ P)) (g : G) :
    ρ (rep (g : G ⧸ P)) x.val = ρ g x.val := by
  have h : ρ (g⁻¹ * rep (g : G ⧸ P)) x.val = x.val := x.property ⟨_, difference g⟩
  conv => rhs; rw [← h, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

def trace : fixed (sub ρ P) →ₗ[R] fixed ρ where
  toFun x := ⟨∑ q : G ⧸ P, ρ (rep q) x.val, by
    intro g
    rw [map_sum]
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    change ρ g (ρ (rep (h : G ⧸ P)) x.val) = ρ (rep ((g*h : G) : G ⧸ P)) x.val
    rw [transport, transport, map_mul, mul_apply_eq_comp]⟩
  map_add' x y := by
    apply Subtype.ext
    simp [map_add, sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    simp [smul_sum]

theorem trace_incl (x : fixed ρ) :
    trace ρ P (incl ρ P x) = P.index • x := by
  apply Subtype.ext
  change ∑ q : G ⧸ P, ρ (rep q) x.val = P.index • x.val
  rw [P.index_eq_card, Nat.card_eq_fintype_card]
  simp [show ∀ g : G, ρ g x.val = x.val from x.property]

def image : Submodule R (fixed ρ) :=
  (LinearMap.range ρ.norm).comap (fixed ρ).subtype

abbrev Tate := (fixed ρ) ⧸ image ρ

def res : Tate ρ →ₗ[R] Tate (sub ρ P) :=
  (image ρ).mapQ (image (sub ρ P)) (incl ρ P) (by
    intro x hx
    obtain ⟨v,hv⟩ : ∃ v, ρ.norm v = x.val := hx
    change x.val ∈ LinearMap.range (sub ρ P).norm
    rw [← hv]
    exact maps_to_norm ρ P v)

def cor : Tate (sub ρ P) →ₗ[R] Tate ρ :=
  (image (sub ρ P)).mapQ (image ρ) (trace ρ P) (by
    intro x hx
    obtain ⟨v,hv⟩ : ∃ v, (sub ρ P).norm v = x.val := hx
    refine ⟨v, ?_⟩
    change ρ.norm v = ∑ q : G ⧸ P, ρ (rep q) x.val
    rw [norm_cosets ρ P, hv])

theorem cor_res (x : Tate ρ) : cor ρ P (res ρ P x) = P.index • x := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    simp only [cor, res, Submodule.mapQ_apply, trace_incl, Submodule.Quotient.mk_smul]

theorem retract (h : IsUnit (P.index : R)) :
    ∃ r : Tate (sub ρ P) →ₗ[R] Tate ρ, Function.LeftInverse r (res ρ P) := by
  refine ⟨(↑(h.unit⁻¹) : R) • cor ρ P, ?_⟩
  intro x
  rw [LinearMap.smul_apply, cor_res, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    show (↑(h.unit⁻¹) : R) * (P.index : R) = 1 from Units.inv_mul h.unit, one_smul]

/-- A character which is trivial on a subgroup with surjective norm has its
Tate quotient annihilated by that subgroup's index. -/
theorem killed (χ : G →* Rˣ) (hχ : ∀ h : P, χ h.val = 1)
    (h : fixed (sub ρ P) ≤ LinearMap.range (sub ρ P).norm)
    (x : Tate (twist ρ χ)) : P.index • x = 0 := by
  rw [← cor_res (twist ρ χ) P x]
  suffices hzero : res (twist ρ χ) P x = 0 by rw [hzero, map_zero]
  have he : sub (twist ρ χ) P = sub ρ P := by
    ext a v
    simp [sub, twist, hχ]
  suffices ht : ∀ z : Tate (sub (twist ρ χ) P), z = 0 from ht _
  rw [he]
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ y => exact (Submodule.Quotient.mk_eq_zero _).mpr (h y.property)

end Norms

end LieVertices

end
end CommutingLifts
