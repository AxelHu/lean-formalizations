import RenewalDrift

/-! The entropy per step is bounded by every successive increment.
Consequently the excess of a finite product entropy above its linear
growth never decreases. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

theorem rate_le_slope (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    (m : ℕ) :
    rateBits p f ≤ positionBits p f (m+1) - positionBits p f m := by
  let H := positionBits p f
  let D := H (m+1) - H m
  let C := H m - m * D
  have le (n : ℕ) (hn : m ≤ n) : H n ≤ C + n * D := by
    induction n, hn using Nat.le_induction with
    | base => simp [C]
    | succ n h ih =>
      have d : H (n+1) - H n ≤ D := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
        exact slope_decreases cost inj m k
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [d,ih]
  have lim := (tendsto_const_div_atTop_nhds_zero_nat C).add_const D
  rw [zero_add] at lim
  refine le_of_tendsto_of_tendsto (rate_limit cost f) lim ?_
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m] with n hn h
  have pos : 0 < (n:ℝ) := by positivity
  simpa only [add_div,mul_div_cancel_left₀ _ pos.ne'] using
    div_le_div_of_nonneg_right (le n h) pos.le

theorem excess_monotone (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i)) :
    Monotone (fun m : ℕ => positionBits p f m - m * rateBits p f) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [Nat.cast_succ,add_mul,one_mul]
  linarith only [rate_le_slope cost inj m]

/-- A delay of one or more steps requires no limit argument. -/
theorem residual_lower (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    {m n : ℕ} (h : m ≤ n) :
    positionBits p f m - m * rateBits p f ≤ positionBits p f n - n * rateBits p f :=
  excess_monotone cost inj h

end Renewal
end
