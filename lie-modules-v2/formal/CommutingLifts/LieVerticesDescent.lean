module
public import CommutingLifts.LieVerticesNorms
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Nat.Prime.Int

/-!
# Integral descent of norms from local Sylow subgroups
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Norms

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    (ρ : Representation ℤ G M)

/-- A local Sylow computation, allowing any model for the localization.
No injectivity of localization and no freeness are required. -/
def Local (p : ℕ) (_hp : p.Prime) : Prop :=
  ∃ (T : Sylow p G) (S : Submonoid ℤ), (∀ s : S, ¬(p : ℤ) ∣ s.val) ∧
    ∃ (L : Type) (_ : AddCommGroup L) (f : M →ₗ[ℤ] L)
      (σ : Representation ℤ T L), IsLocalizedModule S f ∧
      (∀ (g : T) (v : M), f (ρ g.val v) = σ g (f v)) ∧
      fixed σ ≤ LinearMap.range σ.norm

theorem clear {S : Submonoid ℤ} {L : Type} [AddCommGroup L]
    (f : M →ₗ[ℤ] L) (σ : Representation ℤ G L) [IsLocalizedModule S f]
    (he : ∀ (g : G) (v : M), f (ρ g v) = σ g (f v))
    (hn : fixed σ ≤ LinearMap.range σ.norm) {x : M} (hx : x ∈ fixed ρ) :
    ∃ s : S, s.val • x ∈ LinearMap.range ρ.norm := by
  have hx' : f x ∈ fixed σ := by
    intro g
    rw [← he, hx g]
  obtain ⟨y,hy⟩ := hn hx'
  obtain ⟨⟨z,d⟩,hz⟩ := IsLocalizedModule.surj S f y
  change d.val • y = f z at hz
  have h : f (ρ.norm z) = f (d.val • x) := by
    rw [norm_apply, map_sum]
    simp only [he]
    rw [← norm_apply, ← hz, map_zsmul, hy, map_zsmul]
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists S f).mp h
  refine ⟨c*d, c.val • z, ?_⟩
  rw [map_zsmul, Submonoid.coe_mul, mul_smul]
  exact hc

theorem local_lifts {p : ℕ} {hp : p.Prime} (h : Local ρ p hp)
    {x : M} (hx : x ∈ fixed ρ) :
    ∃ d : ℤ, ¬(p : ℤ) ∣ d ∧ d • x ∈ LinearMap.range ρ.norm := by
  obtain ⟨T, S, hS, L, inst, f, σ, hf, he, hn⟩ := h
  let : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨s,z,hz⟩ := clear (sub ρ T) (S := S) f σ he hn
    (x := x) (fun g => hx g.val)
  refine ⟨(T.toSubgroup.index : ℤ) * s.val, ?_, z, ?_⟩
  · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_mul
      (mt Int.natCast_dvd_natCast.mp T.not_dvd_index) (hS s)
  rw [mul_smul, Nat.cast_smul_eq_nsmul]
  exact index_lifts ρ T ((fixed ρ).smul_mem s.val hx) hz

/-- It suffices to do one localized calculation for each prime dividing
the group order. -/
theorem integral (h : ∀ (p : ℕ) (hp : p.Prime), p ∣ Fintype.card G → Local ρ p hp) :
    fixed ρ ≤ LinearMap.range ρ.norm := by
  intro x hx
  let q := LinearMap.range ρ.norm
  let a : M ⧸ q := Submodule.Quotient.mk x
  have hd : addOrderOf a ∣ Fintype.card G := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    unfold a
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, by rw [norm_apply]; simp [show ∀ g : G, ρ g x = x from hx]⟩
  have ho : addOrderOf a = 1 := by
    by_contra hne
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨d,hpd,hdx⟩ := local_lifts ρ (h p hp (hpa.trans hd)) hx
    apply hpd
    apply (Int.natCast_dvd_natCast.mpr hpa).trans
    rw [addOrderOf_dvd_iff_zsmul_eq_zero]
    unfold a
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hdx
  have hz : a = 0 := by simpa [ho] using addOrderOf_nsmul_eq_zero a
  exact (Submodule.Quotient.mk_eq_zero q).mp hz

omit [Fintype G] in
theorem sign_index (χ : G →* ℤˣ) : χ.ker.index ∣ 2 := by
  rw [Subgroup.index_ker, ← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
  exact χ.range.card_subgroup_dvd_card

def LocalAt (P : Subgroup G) : Prop :=
  ∀ (p : ℕ) (hp : p.Prime), p ∣ Fintype.card P → Local (sub ρ P) p hp

theorem integral_at (P : Subgroup G) (h : LocalAt ρ P) :
    fixed (sub ρ P) ≤ LinearMap.range (sub ρ P).norm := integral _ h

/-- The signed image contains twice its eigensublattice. The input is
ordinary local norm-surjectivity only for Sylow subgroups of the kernel. -/
theorem signed (χ : G →* ℤˣ)
    (h : LocalAt ρ χ.ker) {x : M}
    (hx : ∀ g, ρ g x = (χ g : ℤ) • x) :
    (2 : ℕ) • x ∈ LinearMap.range (twist ρ χ).norm := by
  let w : fixed (twist ρ χ) := ⟨x, (fixed_twist ρ χ x).mpr hx⟩
  let a : Tate (twist ρ χ) := Submodule.Quotient.mk w
  have hi := killed ρ χ.ker χ (fun t => t.property) (integral_at ρ χ.ker h) a
  have hd : addOrderOf a ∣ 2 :=
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hi).trans (sign_index χ)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero] at hd
  unfold a at hd
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hd
  exact hd

end Norms

end LieVertices

end
end CommutingLifts
