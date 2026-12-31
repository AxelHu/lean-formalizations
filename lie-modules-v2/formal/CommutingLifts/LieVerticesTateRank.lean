module
public import CommutingLifts.LieVerticesTateClean

/-!
# Multiplicity of the uniform factor by stripping the residue-prime part.
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Norms Higher Dynkin Smith IsLocalRing CycleCount
namespace TransferZero

variable {R : Type} [CommRing R] [IsLocalRing R] {p : ℕ} [Fact p.Prime] (hp : ¬IsUnit (p : R))

include hp in
theorem residue_char : CharP (ResidueField R) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (algebraMap R (ResidueField R))]
  exact LocalDefect.nonunit_zero hp

include hp in
theorem nonunit_root {ζ : R} (hζ : IsPrimitiveRoot ζ p) : ¬IsUnit (1 - ζ) := by
  let _ := residue_char hp
  intro hu
  have h := (hu.map (algebraMap R (ResidueField R))).pow p
  apply h.ne_zero
  rw [map_sub,map_one,sub_pow_char,one_pow,← map_pow,hζ.pow_eq_one,map_one,sub_self]

variable {M X : Type} [IsDomain R] [CharZero R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] {n m : ℕ} [Fintype X] [MulAction (Sn n) X]
    {ρ : Rep R (Sn n) M} (b : Monomial ρ X) (hn : 1 ≤ n) (hc : ∀ g x, (b.c g x)^m = 1)
    {K : Type} [Field K] [CharZero K] [Algebra R K] {ξ : K}
    (hK : Function.Injective (algebraMap R K)) (hξ : IsPrimitiveRoot ξ n)

include hp hn hc hK hξ in
theorem local_count (hm : m ≠ 0) {ζ : R} (hζ : IsPrimitiveRoot ζ p) :
    Nonempty (Submodule.torsion R (M ⧸ (ρ.asAlgebraHom (element R n)).range)
        ≃ₗ[R] (Fin (loss b ξ p) → R ⧸ Ideal.span {1 - ζ})) := by
  let _ := residue_char hp
  let _ := Free.of_basis b.basis
  let _ := Module.Finite.of_basis b.basis
  obtain ⟨d,⟨e⟩⟩ := uniform_copies b hp (q := 1 - ζ) (fun _ => ⟨ζ,hζ,rfl⟩) hn hc
  have he := (residue_element (ResidueField R) b (p := p) hm hc).symm
  have hd := LocalDefect.difference K hK _ (nonunit_root hp hζ) e _ he
    (stripped_free b hp hn hc hm)
  rw [rank_difference b hn hξ Fact.out hm hc] at hd
  rw [hd]
  exact ⟨e⟩

end TransferZero

end LieVertices

end
end CommutingLifts
