module

public import CommutingLifts.LieVerticesSignedCycleCriterion
public import CommutingLifts.LieVerticesCycleCountLoss

/-!
# Orbit labels retained and lost when removing the signs
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SignedCycle
noncomputable section

open Module Dynkin Higher CycleCount
open scoped Classical

variable {n : ℕ} {X M : Type} [MulAction (Sn n) X] [AddCommGroup M] [Module ℤ M]
    {ρ : Representation ℤ (Sn n) M} (b : Monomial ρ X)
variable {K : Type} [Field K] {ξ : K}

abbrev Full (n : ℕ) (X : Type) [MulAction (Sn n) X] :=
  {o : Orbit n X // len o = n}

abbrev NegativeHalf := {o : Orbit n X // 2 * len o = n ∧ weight b o = -1}

/-- A lost admissible orbit is precisely a half-length orbit of negative return sign. -/
theorem lost_iff (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (o : Orbit n X) :
    Admissible b ξ o ∧ 2 ∣ mult o ↔ 2 * len o = n ∧ weight b o = -1 := by
  constructor
  · rintro ⟨ha, hd⟩
    have hm := Nat.dvd_antisymm (admissible_divides b hn hξ (coeff_sq b) ha) hd
    have hl := (mult_eq_iff hn o 2).mp hm
    exact ⟨hl, (half_iff b hn hξ hl).mp ha⟩
  rintro ⟨hl, hw⟩
  exact ⟨(half_iff b hn hξ hl).mpr hw, ((mult_eq_iff hn o 2).mpr hl).symm.dvd⟩

/-- The stripped basis has the original orbit action with every coefficient equal to one. -/
theorem unsigned_coeff (g : Sn n) (x : X) : (stripped b 2 2).c g x = 1 := by
  have h := stripped_power b 2 (by decide) (coeff_sq b) g x
  have he : primeComplement 2 2 = 1 := by
    rw [primeComplement, Nat.prime_two.factorization_self, pow_one, Nat.div_self (by decide)]
  rwa [he, pow_one] at h

theorem unsigned_action (g : Sn n) (x : X) :
    poweredRep b (stripExponent 2 2) g (b.basis x) = b.basis (g • x) := by
  have h := (stripped b 2 2).move g x
  rw [unsigned_coeff, Units.val_one, stripped_basis] at h
  exact h.trans ((inferInstance : Module ℤ M).one_smul _)

/-- Stripping the signs keeps exactly the full orbits. -/
theorem keep_iff (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (o : Orbit n X) :
    Admissible (stripped b 2 2) ξ o ↔ len o = n := by
  rw [stripped_iff b hn hξ Nat.prime_two (by decide) (coeff_sq b), admissible_iff b hn hξ]
  constructor
  · rintro ⟨ha, hd⟩
    refine ha.resolve_right (fun h => hd ?_)
    exact ((mult_eq_iff hn o 2).mpr h.1).symm.dvd
  intro h
  refine ⟨Or.inl h, ?_⟩
  rw [(mult_one_iff hn o).mpr h]
  decide

def lostEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    Lost b ξ 2 ≃ NegativeHalf b :=
  Equiv.subtypeEquivRight (lost_iff b hn hξ)

def keepEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    Good (stripped b 2 2) ξ ≃ Full n X :=
  Equiv.subtypeEquivRight (keep_iff b hn hξ)

@[simp]
theorem lostEquiv_val (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (o : Lost b ξ 2) :
    (lostEquiv b hn hξ o).val = o.val := rfl

@[simp]
theorem keepEquiv_val (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    (o : Good (stripped b 2 2) ξ) : (keepEquiv b hn hξ o).val = o.val := rfl

/-- The two summands retain the original cyclic orbit labels. -/
def goodEquiv (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    Good b ξ ≃ Full n X ⊕ NegativeHalf b :=
  (CycleCount.partition b hn hξ Nat.prime_two (by decide) (coeff_sq b)).trans
    (Equiv.sumCongr (keepEquiv b hn hξ) (lostEquiv b hn hξ))

end
end CommutingLifts.LieVertices.SignedCycle
