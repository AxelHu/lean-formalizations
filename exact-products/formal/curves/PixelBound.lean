import PixelCharge
import PixelRequests

noncomputable section
namespace FlagRecovery.Curve.Grid
open MeasureTheory Set Real Filter


/-! Matching upper and lower estimates for the same finite model.
The counted duration uses a single set of equally weighted inputs
which already includes every target. -/

theorem cover_power {n : ℕ} (h : 3 ≤ n) : 2*units n ≤ (2:ℝ)^(5*n) := by
  have p : 32*(n:ℝ) ≤ (8:ℝ)^n := by
    induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      have t : (3:ℝ) ≤ n := by exact_mod_cast h
      rw [pow_succ,Nat.cast_succ]
      linarith
  rw [units_eq,show 5*n=3*n+n+n by omega,pow_add,pow_add,pow_mul]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (2:ℝ)^n))
    (by positivity : 0 ≤ (2:ℝ)^n)]

theorem coefficient {n : ℕ} (h : 3 ≤ n) :
    ((2:ℝ)^n)^2 * ((4+16*(↑(5*n:ℕ):ℝ)) * (1/units n)) ≤ 9 := by
  have t : (3:ℝ) ≤ n := by exact_mod_cast h
  have p := units_pos h
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ p,units_eq]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg ((2:ℝ)^n)),
    sq_nonneg ((2:ℝ)^n)]

theorem sharp_upper {n : ℕ} (h : 3 ≤ n)
    {P T : Finset Pixel} (g : Separated T) (sub : T ⊆ P) :
    (2:ℝ)^n * duration n P T ≤ 3 * P.card := by
  have b : 2 ≤ (2:ℝ)^(5*n) * (1/units n) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (units_pos h)]
    exact cover_power h
  have u := event_upper h g P (5*n) b
  have ct : (T.card:ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card sub
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ ((2:ℝ)^n)^2 * _ := mul_le_mul_of_nonneg_left u (sq_nonneg _)
    _ = ((2:ℝ)^n)^2 * ((4+16*(↑(5*n:ℕ):ℝ)) * (1/units n)) *
          ((P.card:ℝ)*T.card) := by ring
    _ ≤ 9 * ((P.card:ℝ)*T.card) := mul_le_mul_of_nonneg_right (coefficient h) (by positivity)
    _ ≤ 9 * ((P.card:ℝ)*P.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ct (by positivity)) (by norm_num)
    _ = (3*(P.card:ℝ))^2 := by ring

theorem sharp_grid {n : ℕ} (h : 3 ≤ n) :
    (∀ P T : Finset Pixel, Separated T → T ⊆ P →
      (2:ℝ)^n * duration n P T ≤ 3 * P.card) ∧
    (∃ P T : Finset Pixel, P.Nonempty ∧ Separated T ∧ T ⊆ P ∧
      (P.card:ℝ) ≤ 18176 * 2^n * duration n P T) :=
  ⟨fun _ _ g sub => sharp_upper h g sub,
    sites n, grid n, sites_nonempty h, separated h, grid_sites n, sharp_lower h⟩

end FlagRecovery.Curve.Grid
