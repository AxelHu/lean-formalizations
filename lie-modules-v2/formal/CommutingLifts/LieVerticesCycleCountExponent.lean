module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# An explicit exponent removing the p-primary part of roots of unity
-/

@[expose] public section

namespace CommutingLifts.LieVertices.CycleCount
noncomputable section

open Module Finset
open scoped Classical

/-- The part of m prime to p. -/
def primeComplement (p m : ℕ) := m / p ^ m.factorization p

/-- A power divisible by the p-part and congruent to one on the complement. -/
def stripExponent (p m : ℕ) := (p ^ m.factorization p) ^ (primeComplement p m).totient

variable {p m d : ℕ}

theorem complement_pos (p : ℕ) (hm : m ≠ 0) : 0 < primeComplement p m :=
  Nat.ordCompl_pos p hm

theorem complement_coprime (hp : p.Prime) (hm : m ≠ 0) : p.Coprime (primeComplement p m) :=
  Nat.coprime_ordCompl hp hm

theorem strip_mod (hp : p.Prime) (hm : m ≠ 0) :
    stripExponent p m ≡ 1 [MOD primeComplement p m] :=
  Nat.ModEq.pow_totient ((complement_coprime hp hm).pow_left _)

theorem strip_dvd (p : ℕ) (hm : m ≠ 0) : p^m.factorization p ∣ stripExponent p m :=
  dvd_pow_self _ (Nat.totient_pos.mpr (complement_pos p hm)).ne'

section
variable {A : Type*} [Monoid A] {u : A}

theorem strip_power (p : ℕ) (hm : m ≠ 0) (hu : u^m = 1) :
    (u ^ stripExponent p m) ^ primeComplement p m = 1 := by
  obtain ⟨k,hk⟩ := strip_dvd p hm
  rw [← pow_mul,hk,mul_right_comm,primeComplement,Nat.ordProj_mul_ordCompl_eq_self,
    pow_mul,hu,one_pow]

theorem stripped_order (hp : p.Prime) (hm : m ≠ 0) (hu : u^m = 1) :
    p.Coprime (orderOf (u ^ stripExponent p m)) :=
  (complement_coprime hp hm).of_dvd_right
    (orderOf_dvd_of_pow_eq_one (strip_power p hm hu))

theorem strip_fixed (hp : p.Prime) (hm : m ≠ 0) (hu : u^m = 1)
    (hd : u^d = 1) (hpd : ¬p ∣ d) : u ^ stripExponent p m = u := by
  have h : orderOf u ∣ primeComplement p m :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (orderOf_dvd_of_pow_eq_one hu)
      (fun h => hpd (h.trans (orderOf_dvd_of_pow_eq_one hd)))
  exact (pow_eq_pow_of_modEq ((strip_mod hp hm).of_dvd h) (pow_orderOf_eq_one u)).trans
    (pow_one _)
end

/-- Residue equality needs only reducedness. -/
theorem residue_power {F : Type*} [CommRing F] [IsReduced F] [Fact p.Prime] [CharP F p]
    (hm : m ≠ 0) {x : F} (hx : x^m = 1) : x ^ stripExponent p m = x := by
  have hh : x ^ primeComplement p m = 1 := by
    apply iterateFrobenius_inj F p (m.factorization p)
    rw [iterateFrobenius_def,iterateFrobenius_def,one_pow,← pow_mul,mul_comm,
      primeComplement,Nat.ordProj_mul_ordCompl_eq_self,hx]
  exact (pow_eq_pow_of_modEq (strip_mod Fact.out hm) hh).trans (pow_one _)

end
end CommutingLifts.LieVertices.CycleCount
