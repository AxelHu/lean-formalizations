module

public import CommutingLifts.LieVerticesHigherSeries

/-!
# Evolution of the multiplicity series and contribution of degree zero
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries Profile

theorem carry_eq (k : ℕ) :
    (1 + X) * gen (carry k) = (k : PS) * geometric := by
  rw [add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add,coeff_natCast_mul,geometric_coeff,mul_one]
  cases n with
  | zero => rw [coeff_zero_X_mul,add_zero,read]; simp [carry]
  | succ n =>
    rw [coeff_succ_X_mul,read,read]
    by_cases h : n % 2 = 0
    · have he : (n+1) % 2 ≠ 0 := by omega
      simp [carry,h,he]
    have he : (n+1) % 2 = 0 := by omega
    simp [carry,h,he]

theorem advance_eq (b k : ℕ) (f : ℕ → ℕ) :
    gen (advance b k f) = factor b * gen f + gen (carry k) := by
  rw [factor,add_mul,← prev_eq]
  apply PowerSeries.ext
  intro n
  rw [map_add,map_add,coeff_natCast_mul,read,read,read,read]
  simp only [advance,prev,Nat.cast_add,Nat.cast_mul]

theorem advance_zero (b : ℕ) (f : ℕ → ℕ) :
    gen (advance b 0 f) = factor b * gen f := by
  rw [advance_eq,show carry 0 = fun _ => 0 by funext n; simp [carry],gen_empty,add_zero]

/-- The free invariants and the first torsion type transform together. -/
theorem step (u k : ℕ) (f : ℕ → ℕ) :
    (1 + X) * gen (advance (u+1) k f) + ((u*k : ℕ) : PS) =
      factor (u+1) * ((1 + X) * gen f + (k : PS)) := by
  rw [advance_eq,mul_add,carry_eq,factor,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  calc
    _ = (1 + X) * ((↑u + 1 + X * geometric) * gen f) +
        (↑k : PS) * (1 + X * geometric) + ↑u * ↑k := by rw [geometric_add]
    _ = _ := by ring

end Series

end
end CommutingLifts.LieVertices.Higher
