import EMDensity
import Mathlib.Tactic.FieldSimp

/-! # An arc determines the whole new block of low digits -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

/-- A target arc lifted to the line. Its radius on the circle is D/(2N). -/
def arc (N D q u : ℕ) (r z : ℝ) : Prop :=
  ∃ m : ℤ, |(q:ℝ) * ((u:ℝ) + r) - (z + m) * N| < (D:ℝ) / 2

theorem small_multiple {A : ℤ} {D : ℕ} (hd : (D:ℤ) ∣ A) (ha : |(A:ℝ)| < (D:ℝ)) :
    A = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have h : |A| < (D:ℤ) := by exact_mod_cast ha
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- Conditional on the previous low digits and the real offset, even composite
bases give an injection. The arc is open to handle equality at the grid spacing. -/
theorem reverse_unique {D N q u v : ℕ} {r z : ℝ}
    (hD : D ∣ N) (hq : Nat.Coprime q N)
    (hu : u < N) (hv : v < N) (he : u % D = v % D)
    (ha : arc N D q u r z) (hb : arc N D q v r z) : u = v := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  rw [abs_lt] at hm hn
  have hd : (D:ℤ) ∣ (u:ℤ) - v := Nat.modEq_iff_dvd.mp (show v ≡ u [MOD D] from he.symm)
  have hd' : (D:ℤ) ∣ (N:ℤ) := Int.natCast_dvd_natCast.mpr hD
  have hz : (q:ℤ) * ((u:ℤ)-v) - (m-n) * (N:ℤ) = 0 := by
    apply small_multiple (D := D) (dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hd' _))
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  have hcon : q * v ≡ q * u [MOD N] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨m-n, ?_⟩
    push_cast
    linarith
  exact ((Nat.ModEq.cancel_left_of_coprime hq.symm.gcd_eq_one hcon).eq_of_lt_of_lt hv hu).symm

/-- The offset of the large integer word is shared at every height. -/
theorem reverse_read (b q m M k : ℕ) (r : ℝ) (hb : 0 < b) (hk : k ≤ M) :
    (q:ℝ) * b^(M-k) * (((m:ℝ)+r) / b^M) =
      (q:ℝ) * (m / b^k : ℕ) +
        (q:ℝ) * (((m % b^k : ℕ):ℝ) + r) / b^k := by
  have ht : (b:ℝ)^k * (m / b^k : ℕ) + (m % b^k : ℕ) = m := by
    exact_mod_cast Nat.div_add_mod m (b^k)
  rw [show (b:ℝ)^M = (b:ℝ)^(M-k) * b^k by rw [← pow_add, Nat.sub_add_cancel hk]]
  have h₁ : (b:ℝ)^k ≠ 0 := by positivity
  have h₂ : (b:ℝ)^(M-k) ≠ 0 := by positivity
  field_simp
  nlinarith only [congrArg (fun x : ℝ => q*x) ht]

end Empirical
