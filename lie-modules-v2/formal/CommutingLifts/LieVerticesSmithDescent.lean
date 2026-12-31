module

public import CommutingLifts.LieVerticesSmithRestriction

/-!
# Prime-to-p multiples suffice on the actual p-subgroups

For each H, transfer from a Sylow subgroup multiplies a fixed
vector by an index prime to p. Applying this for a prime divisor
of the order of a putative obstruction proves integral descent.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms Dynkin

variable {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    (ρ : Representation ℤ G M)

/-- The only local input used in the integral Smith theorem. -/
def LocalPowers : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ P : Subgroup G, IsPGroup p P →
    ∀ x : M, x ∈ fixed (sub ρ P) →
      ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ d • x ∈ LinearMap.range (sub ρ P).norm

theorem local_multiple (h : LocalPowers ρ) (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    {x : M} (hx : x ∈ fixed (sub ρ H)) :
    ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ d • x ∈ LinearMap.range (sub ρ H).norm := by
  let : Fact p.Prime := ⟨hp⟩
  let T := Classical.arbitrary (Sylow p H)
  let Q := T.toSubgroup
  have hs : x ∈ fixed (sub ρ (Q.map H.subtype)) :=
    (nested_fixed ρ H Q).mpr (fun g => hx g.val)
  obtain ⟨b,hb,z,hz⟩ := h p hp (Q.map H.subtype) (T.isPGroup.map H.subtype) x hs
  refine ⟨(Q.index : ℤ)*b,?_,z,?_⟩
  · exact (Nat.prime_iff_prime_int.mp hp).not_dvd_mul
      (mt Int.natCast_dvd_natCast.mp T.not_dvd_index) hb
  rw [mul_smul,Nat.cast_smul_eq_nsmul]
  exact index_lifts _ Q ((fixed (sub ρ H)).smul_mem b hx) ((nested_norm ρ H Q z).symm.trans hz)

theorem covers (h : LocalPowers ρ) : Covered ρ := by
  intro H x hx
  let N := LinearMap.range (sub ρ H).norm
  let y : M ⧸ N := Submodule.Quotient.mk x
  have ho : addOrderOf y = 1 := by
    by_contra hne
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨d,hpd,hw⟩ := local_multiple ρ h H hp hx
    apply hpd
    apply (Int.natCast_dvd_natCast.mpr hd).trans
    rw [addOrderOf_dvd_iff_zsmul_eq_zero]
    unfold y
    rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero]
    exact hw
  have hz : y = 0 := by simpa [ho] using addOrderOf_nsmul_eq_zero y
  exact (Submodule.Quotient.mk_eq_zero N).mp hz

/-- Integral norm surjectivity for the genuine Lie lattice. -/
theorem integral_fixed {n : ℕ} (h : LocalPowers (lieRep ℤ n)) (H : Subgroup (Sn n)) :
    fixed (sub (lieRep ℤ n) H) = LinearMap.range (sub (lieRep ℤ n) H).norm :=
  equality _ (covers _ h) H

end
end CommutingLifts.LieVertices.Smith
