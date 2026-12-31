module

public import CommutingLifts.LieVerticesKlyLetter

/-!
# The full Dynkin cycle has period exactly the alphabet size
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {n i j : ℕ}

theorem first_orbit (hi : i < n) :
    atPos (cycle n n ^ (i+1)) 1 = n-i := by
  induction i with
  | zero =>
    rw [pow_one,atPos,cycle_apply ⟨by omega,le_rfl⟩]
    simp [turn]
  | succ i ih =>
    rw [pow_succ',mul_pos,ih (by omega),atPos,cycle_apply ⟨by omega,le_rfl⟩]
    unfold turn
    split_ifs <;> omega

theorem power_nontrivial (hi : 1 ≤ i) (hin : i < n) : cycle n n ^ i ≠ 1 := by
  intro he
  have h := first_orbit (show i-1 < n by omega)
  rw [Nat.sub_add_cancel hi,he,one_pos] at h
  omega

theorem first_returns (hn : 1 ≤ n) : atPos (cycle n n ^ n) 1 = 1 := by
  have h := first_orbit (show n-1 < n by omega)
  rw [Nat.sub_add_cancel hn] at h
  omega

/-- Every letter lies on the orbit of 1, so return of that letter
forces the whole permutation to return. -/
theorem full_period (hn : 1 ≤ n) : cycle n n ^ n = 1 := by
  ext x
  have hx := mem_Icc.mp x.property
  have ha : atPos (cycle n n ^ (n-x.val+1)) 1 = x.val := by
    rw [first_orbit (by omega)]
    omega
  have hh : atPos (cycle n n ^ n) x.val = x.val := by
    rw [← ha,← mul_pos,← pow_add,add_comm,pow_add,mul_pos,first_returns hn]
  rw [atPos,Perm.ofSubtype_apply_of_mem _ x.property] at hh
  exact hh

theorem cycle_order (hn : 1 ≤ n) : orderOf (cycle n n) = n := by
  have hl := orderOf_pos (cycle n n)
  have hu : orderOf (cycle n n) ≤ n := Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one (full_period hn))
  exact le_antisymm hu (le_of_not_gt fun h => power_nontrivial hl h (pow_orderOf_eq_one _))

end
end CommutingLifts.LieVertices.Kly
