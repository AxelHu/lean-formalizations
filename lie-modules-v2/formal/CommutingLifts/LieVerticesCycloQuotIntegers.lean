module

public import CommutingLifts.LieVerticesCycloQuotDimension
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# The integer ring of a cyclotomic number field
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycloQuot
noncomputable section

open Module NumberField
open scoped Classical

variable (m : ℕ) [NeZero m] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K]

theorem integer_rank : finrank ℤ (𝓞 K) = m.totient := by
  rw [RingOfIntegers.rank]
  exact IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

/-- An integral mth root whose image is the chosen primitive root of the field. -/
def integralZeta : 𝓞 K :=
  ⟨IsCyclotomicExtension.zeta m ℚ K,
    (IsCyclotomicExtension.zeta_spec m ℚ K).isIntegral (NeZero.pos m)⟩

theorem integralZeta_spec : IsPrimitiveRoot (integralZeta m K) m := by
  apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) _
    RingOfIntegers.coe_injective
  exact IsCyclotomicExtension.zeta_spec m ℚ K

variable {p : ℕ}

theorem divisor_root (hd : p ∣ m) :
    IsPrimitiveRoot (integralZeta m K ^ (m / p)) p :=
  IsPrimitiveRoot.pow (NeZero.pos m) (integralZeta_spec m K) (Nat.div_mul_cancel hd).symm

theorem exists_root (hd : p ∣ m) : ∃ ζ : 𝓞 K, IsPrimitiveRoot ζ p :=
  ⟨_,divisor_root m K hd⟩

variable [Fact p.Prime]

omit [NeZero m] in
theorem totient_dvd (hd : p ∣ m) : p-1 ∣ m.totient := by
  rw [← Nat.totient_prime (show p.Prime from Fact.out)]
  exact Nat.totient_dvd_of_dvd hd

/-- The quotient for any primitive pth root in the given integer ring. -/
def integerEquiv {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ p) :
    Residue ζ ≃ₗ[ℤ] (Fin (m.totient / (p-1)) → ZMod p) := by
  rw [← integer_rank m K]
  exact residueEquiv hζ

theorem cyclotomic_factors (hd : p ∣ m) :
    p-1 ∣ m.totient ∧ ∃ ζ : 𝓞 K, IsPrimitiveRoot ζ p ∧
      Associated ((1-ζ)^(p-1)) (p : 𝓞 K) ∧ (∀ x : Residue ζ, p • x = 0) ∧
      Nonempty (Residue ζ ≃ₗ[ℤ] (Fin (m.totient / (p-1)) → ZMod p)) := by
  obtain ⟨ζ,hζ⟩ := exists_root m K hd
  exact ⟨totient_dvd m hd,ζ,hζ,associated_prime hζ,prime_kills hζ,⟨integerEquiv m K hζ⟩⟩

end
end CommutingLifts.LieVertices.CycloQuot
