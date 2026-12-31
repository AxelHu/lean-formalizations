module

public import CommutingLifts.LieVerticesSmallProjective

/-!
# Exactly when the projective part of a Lie ideal is nonzero

For positive degree the only missing cases are the three degrees
2, 3 and 4 in dividing characteristic. The positive direction
uses the tabloid and point tests on the actual Dynkin element.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Module Submodule

variable {n p : ℕ}

private theorem sylow_lower_bound (hp : p.Prime) {e : ℕ}
    (hd : p ^ e ∣ n.factorial) : p ^ e ≤ p ^ n.factorial.factorization p := by
  exact Nat.pow_le_pow_right hp.pos
    ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd)

theorem small_sylow (hp : p.Prime) (hn : 1 ≤ n) (ht : n ≤ 4) (hd : p ∣ n) :
    (n-1).factorial < p ^ n.factorial.factorization p := by
  have hl := Nat.le_of_dvd hn hd
  have hm := hp.two_le
  have h : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases h with rfl | rfl | rfl
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    exact lt_of_lt_of_le (show (2-1).factorial < 2 ^ 1 by decide)
      (sylow_lower_bound Nat.prime_two (by decide))
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    exact lt_of_lt_of_le (show (3-1).factorial < 3 ^ 1 by decide)
      (sylow_lower_bound Nat.prime_three (by decide))
  · have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
    exact lt_of_lt_of_le (show (4-1).factorial < 2 ^ 3 by decide)
      (sylow_lower_bound Nat.prime_two (by decide))

variable (K : Type) [Field K]

/-- A quantitative lower bound for every nonzero projective submodule.
The inclusion need not be supplied with a retraction. -/
theorem summand_bound (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 1 ≤ n)
    {J : Submodule (GroupRing K n) (GroupRing K n)} (hj : J ≤ lie K n)
    (ht : Nontrivial J) (hp : Module.Projective (GroupRing K n) J) :
    p ^ n.factorial.factorization p ≤ (n-1).factorial := by
  let : FiniteDimensional K (GroupRing K n) :=
    Module.Finite.of_basis (MonoidAlgebra.basis _ K)
  have h₁ := Nat.le_of_dvd (Module.finrank_pos (R := K) (M := J))
    (lie_sylow_divides K p J hp)
  have h₂ := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective ((inclusion hj).restrictScalars K) from inclusion_injective hj)
  rw [dimension K hn] at h₂
  exact h₁.trans h₂

theorem has_projective_of_dvd_iff (p : ℕ) [Fact p.Prime] [CharP K p]
    (hn : 1 ≤ n) (hd : p ∣ n) : HasProjective (lie K n) ↔ 5 ≤ n := by
  constructor
  · rintro ⟨J,ht,hp,hj,_⟩
    by_contra h
    exact (small_sylow Fact.out hn (by omega) hd).not_ge (summand_bound K p hn hj ht hp)
  · exact fun h => projective_at_prime p h hd K

theorem has_projective_iff (p : ℕ) [Fact p.Prime] [CharP K p] (hn : 1 ≤ n) :
    HasProjective (lie K n) ↔ ¬ p ∣ n ∨ 5 ≤ n := by
  by_cases h : p ∣ n
  · simp [h,has_projective_of_dvd_iff K p hn h]
  · refine iff_of_true ?_ (.inl h)
    exact ⟨_, nontrivial_lie K hn, (projective_iff K p hn).mpr h, le_rfl, LinearMap.id, rfl⟩

end
end CommutingLifts.LieVertices.Small
