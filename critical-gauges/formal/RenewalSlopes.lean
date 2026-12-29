import RenewalIncrements

/-! A decreasing sequence of finite-time upper bounds for the entropy
rate. In particular the conditional entropy of the first letter given
the product increases all the way to the entropy deficit. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

open Report
variable {A X : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Measure A} [IsProbabilityMeasure p] {f : A → X → X}

theorem slope_le_mean (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    {n : ℕ} (hn : 0 < n) :
    positionBits p f (n+1) - positionBits p f n ≤ positionBits p f n / n := by
  let H := positionBits p f
  let D := H (n+1) - H n
  have bound (m : ℕ) (h : m ≤ n) : m * D ≤ H m := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact nonneg_bits _ _ _
    | succ m ih =>
      have hm := Nat.le_of_succ_le h
      have d : D ≤ H (m+1) - H m := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
        unfold D
        rw [hk]
        exact slope_decreases cost inj m k
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [d,ih hm]
  exact (le_div_iff₀' (show (0:ℝ) < n by positivity)).mpr (bound n le_rfl)

theorem slope_limit (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i)) :
    Tendsto (fun n => positionBits p f (n+1) - positionBits p f n)
      atTop (𝓝 (rateBits p f)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rate_limit cost f) (Eventually.of_forall (rate_le_slope cost inj)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact slope_le_mean cost inj hn

/-- H(first | product of n+1 letters), in bits. -/
def headUncertainty (p : Measure A) (f : A → X → X) (n : ℕ) : ℝ :=
  H (draw p (n+1)) (markedProduct f) - H (draw p (n+1)) (readProduct f)

theorem uncertainty_eq (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i))
    (n : ℕ) : headUncertainty p f n = letterH p -
    (positionBits p f (n+1) - positionBits p f n) := by
  rw [headUncertainty,(marked_cost cost inj n).2,H_product]
  ring

theorem uncertainty_monotone (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i)) :
    Monotone (headUncertainty p f) := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uncertainty_eq cost inj,uncertainty_eq cost inj]
  exact sub_le_sub_left (slope_decreases cost inj n k) _

theorem uncertainty_limit (cost : FiniteLetters p) (inj : ∀ i, Function.Injective (f i)) :
    Tendsto (headUncertainty p f) atTop (𝓝 (letterH p - rateBits p f)) :=
  (tendsto_const_nhds.sub (slope_limit cost inj)).congr'
    (Eventually.of_forall fun n => (uncertainty_eq cost inj n).symm)

end Renewal
end
