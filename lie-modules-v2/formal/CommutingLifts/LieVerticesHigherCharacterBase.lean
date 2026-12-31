module

public import CommutingLifts.LieVerticesHigherCharacterShift

/-!
# The two-colour generating law for a twisted cyclic augmentation lattice
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

variable {R B : Type} [CommRing R] [IsDomain R] [Group B] [Fintype B]

namespace Character

variable (χ : B →* Rˣ) (s : B)

open PowerSeries Series

/-- Index zero corresponds to cohomological degree one. -/
def pulse (n : ℕ) := if n % 2 = 1 then 1 else 0

theorem pulse_series : (1 + X) * gen pulse = X * geometric := by
  rw [add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add]
  cases n with
  | zero => rw [coeff_zero_X_mul,read]; simp [pulse]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,read,read,geometric_coeff]
    by_cases h : n % 2 = 1
    · have he : (n+1) % 2 ≠ 1 := by omega
      simp [pulse,h,he]
    have he : (n+1) % 2 = 1 := by omega
    simp [pulse,h,he]

variable (hs : Generates s) (hn : χ s ≠ 1)

def profile (p : ℕ) : Profile (source χ) (p : R) (q χ s) (size p 0) (fun _ => 0) pulse where
  zero := by
    rw [show size p 0 = 1 by simp [size]]
    exact (zeroIso χ s hn).trans (LinearEquiv.funUnique (Fin 1) R R).symm
  positive n := by
    refine (shiftIso χ s hn n).trans
      (?_ : GroupH (line χ) n ≃ₗ[R] Powers.Blocks (p : R) (q χ s) 0 (pulse n))
    by_cases h : n % 2 = 0
    · rw [show pulse n = 0 by simp [pulse,h]]
      exact (evenIso χ s hs hn n h).trans (Powers.none _ _).symm
    rw [show pulse n = 1 by simp [pulse,show n % 2 = 1 by omega]]
    obtain _ | m := n
    · omega
    exact (oddIso χ s hs hn m (by omega)).trans (Powers.oneSecond _ _).symm

def base (p : ℕ) : Twist (source χ) p 0 (q χ s) where
  f := fun _ => 0
  g := pulse
  profile := profile χ s hs hn p
  first := by
    rw [gen_empty,mul_zero,zero_add,P_one,geometric_mul]
    simp [size]
  second := by rw [pulse_series,P_one]

end Character

end
end CommutingLifts.LieVertices.Higher
