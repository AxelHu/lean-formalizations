module

public import CommutingLifts.LieVerticesCycleCountAdmissible

/-!
# Admissible orbits of a signed permutation basis
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SignedCycle
noncomputable section

open Module Dynkin Higher CycleCount
open scoped Classical

variable {n : ℕ} {X M : Type} [MulAction (Sn n) X] [AddCommGroup M] [Module ℤ M]
    {ρ : Representation ℤ (Sn n) M} (b : Monomial ρ X)
variable {K : Type} [Field K] {ξ : K}

/-- Every integral monomial coefficient is a sign. -/
theorem coeff_sq (g : Sn n) (x : X) : (b.c g x) ^ 2 = 1 := Int.units_sq _

theorem mult_eq_iff (hn : 1 ≤ n) (o : Orbit n X) (d : ℕ) :
    mult o = d ↔ d * len o = n := by
  constructor
  · rintro rfl
    rw [mul_comm, len_mul hn]
  intro h
  apply Nat.eq_of_mul_eq_mul_left (len_pos hn o)
  rw [len_mul hn, mul_comm, h]

theorem mult_one_iff (hn : 1 ≤ n) (o : Orbit n X) : mult o = 1 ↔ len o = n := by
  rw [mult_eq_iff hn, one_mul]

/-- The return sign of a full orbit is forced. -/
theorem full_weight (hn : 1 ≤ n) {o : Orbit n X} (h : len o = n) :
    weight b o = 1 := by
  have hw := weight_order b hn o
  rwa [(mult_one_iff hn o).mpr h, pow_one] at hw

/-- At half length the primitive return root has order two. -/
theorem half_iff (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n)
    {o : Orbit n X} (h : 2 * len o = n) :
    Admissible b ξ o ↔ weight b o = -1 := by
  have hd := (mult_eq_iff hn o 2).mpr h
  have hr := return_root hn hξ o
  rw [hd] at hr
  constructor
  · intro ha
    refine (Int.units_eq_one_or _).resolve_left ?_
    intro hw
    apply hr.ne_one one_lt_two
    rw [Admissible, hw, Units.val_one, map_one] at ha
    exact ha.symm
  · intro hw
    rw [Admissible, hw, Units.val_neg, Units.val_one, map_neg, map_one,
      hr.eq_neg_one_of_two_right]

/-- The two cases are disjoint, and the doubled length condition also handles odd degrees. -/
theorem admissible_iff (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (o : Orbit n X) :
    Admissible b ξ o ↔ len o = n ∨ (2 * len o = n ∧ weight b o = -1) := by
  constructor
  · intro ha
    have hd := admissible_divides b hn hξ (coeff_sq b) ha
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact Or.inl ((mult_one_iff hn o).mp h)
    · have hl := (mult_eq_iff hn o 2).mp h
      exact Or.inr ⟨hl, (half_iff b hn hξ hl).mp ha⟩
  rintro (h | ⟨h, hw⟩)
  · rw [Admissible, full_weight b hn h, Units.val_one, map_one, h, hξ.pow_eq_one]
  · exact (half_iff b hn hξ h).mpr hw

end
end CommutingLifts.LieVertices.SignedCycle
