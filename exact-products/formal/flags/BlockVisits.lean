import BlockIncrease

/-! Sum the block estimate over all starts. Blocks may overlap.
Only the last l terms survive, even when the time horizon is below l. -/

noncomputable section
namespace FlagRecovery.Occupation
open MeasureTheory Set Finset

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {R v C B : ℝ} {l : ℕ}

/-- Conditions on the centred process. A block of length l need only have
conditional mean zero and the two conditional moment bounds. -/
structure Blocks (μ : Measure Ω) (X : ℕ → Ω → ℝ) (l : ℕ) (v C B : ℝ) where
  past : ℕ → MeasurableSpace Ω
  sub : ∀ i, past i ≤ m₀
  seen : ∀ i, Measurable[past i] (X i)
  integrable : ∀ i, Integrable (X i) μ
  growth : ∀ i, (∫ x, |X i x| ∂μ) ≤ B * Real.sqrt (i+1 : ℝ)
  mart : ∀ i, μ[X (i+l)-X i | past i] =ᵐ[μ] 0
  square : ∀ i, Integrable (fun x => (X (i+l) x-X i x)^2) μ
  fourth : ∀ i, Integrable (fun x => (X (i+l) x-X i x)^4) μ
  variance : ∀ i, (fun _ => v) ≤ᵐ[μ] μ[fun x => (X (i+l) x-X i x)^2 | past i]
  upper : ∀ i, μ[fun x => (X (i+l) x-X i x)^4 | past i] ≤ᵐ[μ] (fun _ => C)

def visits (X : ℕ → Ω → ℝ) (n : ℕ) (R : ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ range n, {x | |X i x| ≤ R}.indicator (1 : Ω → ℝ) x

omit m₀ in
theorem nonnegative (X : ℕ → Ω → ℝ) (n : ℕ) (R : ℝ) (x : Ω) :
    0 ≤ visits X n R x := by
  apply sum_nonneg
  exact fun _ _ => indicator_nonneg (fun _ _ => by simp) _

omit m₀ in
theorem expand {n n' : ℕ} {R' : ℝ} (hn : n ≤ n') (hr : R ≤ R')
    (X : ℕ → Ω → ℝ) (x : Ω) : visits X n R x ≤ visits X n' R' x := by
  unfold visits
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) ?_) ?_
  · exact fun _ _ _ => indicator_nonneg (fun _ _ => by simp) _
  · refine sum_le_sum fun i _ => ?_
    simp only [indicator, mem_setOf_eq, Pi.one_apply]
    split_ifs <;> linarith

omit m₀ in
theorem end_terms (l n : ℕ) (F : ℕ → ℝ) (G : ℝ)
    (p : ∀ i, 0 ≤ F i) (a : ∀ i < l, F (n+i) ≤ G) :
    ∑ i ∈ range n, (F (i+l) - F i) ≤ l * G := by
  have eq := sum_range_add F n l
  rw [Nat.add_comm n l, sum_range_add] at eq
  have t : ∑ i ∈ range l, F (n+i) ≤ l * G := by
    simpa using (sum_le_sum (s := range l) fun i hi => a i (mem_range.mp hi))
  rw [sum_sub_distrib]
  simp_rw [Nat.add_comm _ l]
  linarith only [eq,t,show 0 ≤ ∑ i ∈ range l, F i from sum_nonneg fun i _ => p i]

namespace Blocks
variable (h : Blocks μ X l v C B)
include h

omit [IsProbabilityMeasure μ] in
theorem measurable (i : ℕ) : Measurable (X i) := (h.seen i).mono (h.sub i) le_rfl

theorem finite (n : ℕ) (R : ℝ) : Integrable (visits X n R) μ := by
  unfold visits
  exact integrable_finset_sum _ fun i _ =>
    (show Integrable (1 : Ω → ℝ) μ from integrable_const _).indicator (band_measurable R (h.measurable i))

theorem expectation (n : ℕ) (pos : 0 < R) (large : 2*C ≤ v*R^2) (bp : 0 ≤ B) :
    (v/2) * (∫ x, visits X n R x ∂μ) ≤
      l * (4*R * (B * Real.sqrt (n+l : ℝ))) := by
  unfold visits
  rw [integral_finset_sum _ (fun i _ =>
    (show Integrable (1 : Ω → ℝ) μ from integrable_const _).indicator (band_measurable R (h.measurable i))), mul_sum]
  refine le_trans ?_ (end_terms l n (fun i => ∫ x, cost R (X i x) ∂μ)
    (4*R * (B * Real.sqrt (n+l : ℝ))) ?_ ?_)
  · apply sum_le_sum
    intro i _
    rw [integral_indicator_one (band_measurable R (h.measurable i))]
    exact increase (h.sub i) pos large (h.seen i) (h.measurable (i+l))
      (h.integrable i) (h.integrable (i+l)) (h.mart i)
      (h.square i) (h.fourth i) (h.variance i) (h.upper i)
  · exact fun i => integral_nonneg fun x => positive pos.le (X i x)
  · intro i hi
    have test := integral_mono (icost pos.le (h.measurable (n+i)) (h.integrable (n+i)))
      ((h.integrable (n+i)).abs.const_mul (4*R)) (fun x => linear pos.le _)
    rw [integral_const_mul] at test
    refine test.trans (mul_le_mul_of_nonneg_left ((h.growth _).trans ?_) (by positivity))
    apply mul_le_mul_of_nonneg_left _ bp
    apply Real.sqrt_le_sqrt
    push_cast
    exact_mod_cast (show n+i+1 ≤ n+l by omega)

end Blocks
end FlagRecovery.Occupation
