module

public import CommutingLifts.LieVerticesSmithHomTrace

/-!
# Transfer of traces from a subgroup of invertible index

Use one Sylow-permuted basis. All stabilizer hypotheses are on
the restriction of the other lattice, and its dual is dealt with
by the generalized inverse argument.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Smith
noncomputable section

open Finset
open scoped Classical

open Module Norms

variable {R G M U X : Type} [CommRing R] [Group G] [Fintype G] [AddCommGroup M]
    [Module R M] [AddCommGroup U] [Module R U] (ρ : Representation R G M)
    (σ : Representation R G U) (P : Subgroup G)

theorem transfer_norm (hi : IsUnit (P.index : R))
    (h : fixed (sub ρ P) ≤ (sub ρ P).norm.range) : fixed ρ ≤ ρ.norm.range := by
  intro x hx
  obtain ⟨z,hz⟩ := h (show x ∈ fixed (sub ρ P) from fun g => hx g.val)
  obtain ⟨d,hd⟩ := hi
  refine ⟨(d⁻¹).val • z,?_⟩
  rw [map_smul,index_lifts ρ P hx hz,← Nat.cast_smul_eq_nsmul R,← hd,smul_smul]
  simp

variable [MulAction P X] [Fintype X] (b : Basis X R U)
    (hb : ∀ (g : P) (x : X), σ g.val (b x) = b (g • x))

omit [Fintype X] in
include hb in
theorem transfer_from (hi : IsUnit (P.index : R)) (h : Covered (sub ρ P)) :
    fixed (σ.linHom ρ) ≤ (σ.linHom ρ).norm.range :=
  transfer_norm _ P hi (from_permutation_trace (sub ρ P) (sub σ P) b hb h)

include hb in
theorem transfer_to [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [Module.Free R M] [Module.Finite R M]
    (hi : IsUnit (P.index : R)) (h : Covered (sub ρ P)) :
    fixed (ρ.linHom σ) ≤ (ρ.linHom σ).norm.range :=
  transfer_norm _ P hi
    (to_permutation_trace (sub ρ P) (sub σ P) b hb (covered_dual _ h))

end
end CommutingLifts.LieVertices.Smith
