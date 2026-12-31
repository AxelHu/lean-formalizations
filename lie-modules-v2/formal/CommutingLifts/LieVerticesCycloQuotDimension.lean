module

public import CommutingLifts.LieVerticesCycloQuotLattice

/-!
# Dimensions and elementary abelian structure of a prime cyclotomic quotient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycloQuot
noncomputable section

open Module Finset
open scoped Classical

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime] {ζ : R}
variable [Module.Free ℤ R] [Module.Finite ℤ R]

theorem cardinal_relation (hζ : IsPrimitiveRoot ζ p) :
    Nat.card (Residue ζ) ^ (p-1) = p ^ finrank ℤ R := by
  rw [Residue,← card_power (factor_nonzero hζ),← lattice_card R p]
  exact congrArg (fun I : Ideal R => Nat.card (R ⧸ I))
    (Ideal.span_singleton_eq_span_singleton.mpr (associated_prime hζ))

theorem residue_finite (hζ : IsPrimitiveRoot ζ p) : Finite (Residue ζ) := by
  have hp : Nat.Prime p := Fact.out
  apply Nat.finite_of_card_ne_zero
  intro h
  have he := cardinal_relation hζ
  rw [h,zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at he
  exact pow_ne_zero _ hp.ne_zero he.symm

@[instance_reducible]
def residueModule (hζ : IsPrimitiveRoot ζ p) : Module (ZMod p) (Residue ζ) :=
  AddCommGroup.zmodModule (prime_kills hζ)

theorem dimension (hζ : IsPrimitiveRoot ζ p) :
    let _ := residueModule hζ
    finrank (ZMod p) (Residue ζ) * (p-1) = finrank ℤ R := by
  let _ := residueModule hζ
  have hp : Nat.Prime p := Fact.out
  have := residue_finite hζ
  have : Module.Finite (ZMod p) (Residue ζ) := Module.Finite.of_finite
  have he := cardinal_relation hζ
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,← pow_mul,
    Nat.pow_right_inj hp.one_lt] at he
  exact he

theorem rank_dvd (hζ : IsPrimitiveRoot ζ p) : p-1 ∣ finrank ℤ R :=
  ⟨_,(dimension hζ).symm.trans (mul_comm _ _)⟩

theorem residue_rank (hζ : IsPrimitiveRoot ζ p) :
    let _ := residueModule hζ
    finrank (ZMod p) (Residue ζ) = finrank ℤ R / (p-1) :=
  (Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt (Nat.Prime.one_lt Fact.out))
    (dimension hζ).symm).symm

/-- Restricting to the integers gives exactly the stated number of
cyclic summands, each of order p. -/
def residueEquiv (hζ : IsPrimitiveRoot ζ p) :
    Residue ζ ≃ₗ[ℤ] (Fin (finrank ℤ R / (p-1)) → ZMod p) := by
  let _ := residueModule hζ
  have := residue_finite hζ
  have : Module.Finite (ZMod p) (Residue ζ) := Module.Finite.of_finite
  rw [← residue_rank hζ]
  exact (finBasis (ZMod p) (Residue ζ)).equivFun.toAddEquiv.toIntLinearEquiv

theorem elementary (hζ : IsPrimitiveRoot ζ p) {n : ℕ} (hn : finrank ℤ R = n) :
    Associated ((1-ζ)^(p-1)) (p : R) ∧ (∀ x : Residue ζ, p • x = 0) ∧
      p-1 ∣ n ∧ Nonempty (Residue ζ ≃ₗ[ℤ] (Fin (n/(p-1)) → ZMod p)) := by
  subst n
  exact ⟨associated_prime hζ,prime_kills hζ,rank_dvd hζ,⟨residueEquiv hζ⟩⟩

end
end CommutingLifts.LieVertices.CycloQuot
