module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Prime cyclotomic factors in an arbitrary integral domain
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycloQuot
noncomputable section

open Module Finset Polynomial
open scoped Classical

variable {R : Type*} [CommRing R]

abbrev Principal (a : R) := R ⧸ Ideal.span ({a} : Set R)

abbrev Residue (ζ : R) := Principal (1-ζ)

variable [IsDomain R] {p : ℕ} [Fact p.Prime] {ζ : R}

/-- No factoriality assumption is needed to compare the principal ideals. -/
theorem associated_factor (hζ : IsPrimitiveRoot ζ p) {η : R}
    (hη : η ∈ primitiveRoots p R) : Associated (1-ζ) (1-η) := by
  obtain ⟨i,_,hi,rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa only [neg_sub] using
    (hζ.associated_sub_one_pow_sub_one_of_coprime hi).neg_left.neg_right

theorem product_formula (hζ : IsPrimitiveRoot ζ p) :
    (∏ η ∈ primitiveRoots p R, (1-η)) = (p : R) := by
  have h : eval 1 (cyclotomic p R) = (p : R) := eval_one_cyclotomic_prime
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ,eval_prod] at h
  simpa only [eval_sub,eval_X,eval_C] using h

theorem associated_prime (hζ : IsPrimitiveRoot ζ p) :
    Associated ((1-ζ)^(p-1)) (p : R) := by
  have hp : Nat.Prime p := Fact.out
  have h := Associated.prod (primitiveRoots p R) (fun _ => 1-ζ) (fun η => 1-η)
    (fun _ hη => associated_factor hζ hη)
  rw [prod_const,hζ.card_primitiveRoots,Nat.totient_prime hp,product_formula hζ] at h
  exact h

omit [IsDomain R] in
theorem factor_nonzero (hζ : IsPrimitiveRoot ζ p) : 1-ζ ≠ 0 :=
  sub_ne_zero.mpr (hζ.ne_one (Nat.Prime.one_lt Fact.out)).symm

theorem factor_dvd (hζ : IsPrimitiveRoot ζ p) : 1-ζ ∣ (p : R) := by
  have hp : Nat.Prime p := Fact.out
  exact (dvd_pow_self _ (Nat.sub_pos_of_lt hp.one_lt).ne').trans (associated_prime hζ).dvd

theorem prime_zero (hζ : IsPrimitiveRoot ζ p) : (p : Residue ζ) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span ({1-ζ} : Set R))),
    Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact factor_dvd hζ

theorem prime_kills (hζ : IsPrimitiveRoot ζ p) (x : Residue ζ) : p • x = 0 := by
  rw [nsmul_eq_mul,prime_zero hζ,zero_mul]

end
end CommutingLifts.LieVertices.CycloQuot
