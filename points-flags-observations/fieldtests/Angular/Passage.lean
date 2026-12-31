import Angular.Sampling
import Angular.Lengths

/-! # Arbitrary accuracy before the choice of local scores -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Accuracy

open Finset
variable {Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    {b : ℕ → Measure Ω} {x : Ω} {K N : ℕ → ℕ} {J : ℕ → Run Ω V W}
    {d : ℕ} {β C : ℝ}

def totalCost (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (b : ℕ → Measure Ω)
    (x : Ω) (n : ℕ) :=
  ∑ j ∈ range (K n), (J n).charge b x j

lemma total_nn (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (b : ℕ → Measure Ω)
    (x : Ω) (n : ℕ) : 0 ≤ totalCost J K b x n :=
  sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (le_max_left _ _)

/-- Endpoint and local errors, allowing the score sequence itself to
depend on the chosen tolerance and depth. -/
def Fits (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (b : ℕ → Measure Ω) (x : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ (S : ℕ → ℝ) (B e : ℝ),
    (∀ j < (J n).lag, -B ≤ (J n).surprise b x j - S j) ∧
    (∀ j < (J n).lag, (J n).surprise b x (K n+j) - S (K n+j) ≤ B) ∧
    (∀ j < K n, (J n).overhang b x j ≤ e) ∧
    (∀ j < K n, S (j+(J n).lag)-S j-e ≤ (J n).advance b x j) ∧
    (∀ j < K n, (J n).predict b x j ≤ e) ∧
    4*(J n).lag*B + 5*K n*e ≤ ε * n

theorem timing (hβ : 0 < β)
    (hN : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (hk : ∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n)
    [∀ n, IsFiniteMeasure (b n)]
    (ht : ∀ᶠ n in atTop, ∀ j < K n, (J n).Passed b x (priceAt n (N n)) j)
    (h : Fits J K b x) :
    Tendsto (fun n ↦ totalCost J K b x n / n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ := (aggregate_cost hβ hN hk).eventually
    (gt_mem_nhds (show 0 < ε/6 by positivity))
  filter_upwards [ht,h _ (half_pos hε),h₁,eventually_gt_atTop 0] with n hn h₂ h₃ h₀
  obtain ⟨S,B,e,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h₂
  have hp : (0:ℝ) < n := by positivity
  have hh : totalCost J K b x n ≤ 4*(J n).lag*B+K n*(5*e+3*priceAt n (N n)) :=
    (J n).finite b x S (price_nn _ _) hn h₄ h₅ h₆ h₇ h₈
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (total_nn _ _ _ _ _) hp.le),
    div_lt_iff₀ hp]
  linarith only [hh,h₉,(div_lt_iff₀ hp).mp h₃]

end Accuracy

section Tolerances

open Finset
variable {Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]
    {b : ℕ → Measure Ω} {x : Ω} {K N : ℕ → ℕ} {J : ℕ → Run Ω V W}
    {d : ℕ} {β C : ℝ}

/-- Sufficient conditions at the marginal accuracies used in the text.
The score can be changed for each tolerance, even at fixed times. -/
theorem of_tolerances {L : ℕ} (hL : ∀ᶠ n in atTop, (J n).lag ≤ L)
    (hC : 0 ≤ C) (hk : ∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ S : ℕ → ℝ,
      (∀ j < (J n).lag, -(δ*n) ≤ (J n).surprise b x j - S j) ∧
      (∀ j < (J n).lag, (J n).surprise b x (K n+j) - S (K n+j) ≤ δ*n) ∧
      (∀ j < K n, (J n).overhang b x j ≤ δ * block β n) ∧
      (∀ j < K n, S (j+(J n).lag)-S j-δ * block β n ≤ (J n).advance b x j) ∧
      (∀ j < K n, (J n).predict b x j ≤ δ * block β n)) :
    Fits J K b x := by
  intro ε hε
  let δ := ε / (4*L+5*C+1)
  have hp : 0 < (4*L+5*C+1:ℝ) := by positivity
  have hd : 0 < δ := div_pos hε hp
  filter_upwards [h δ hd,hL,hk] with n hn hl hc
  obtain ⟨S,ha,hb,hc',he,hf⟩ := hn
  refine ⟨S,δ*n,δ*block β n,ha,hb,hc',he,hf,?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
    (show 0 ≤ δ*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc hd.le
  have heq : δ * (4*L+5*C+1) = ε := div_mul_cancel₀ _ hp.ne'
  have h₃ := congrArg (fun a : ℝ ↦ a*n) heq
  linarith only [h₁,h₂,h₃,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]

end Tolerances

section Endpoint

variable {Ω V W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable V] [Countable W]
    {R : Ω → V} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

variable [StandardBorelSpace Ω] [Nonempty Ω]

open Finset

variable {N : ℕ → ℕ} {β : ℝ} {d : ℕ}

/-- Any sequence of admissible grids on the sampled path, including
nonmeasurable pathwise selections after the simultaneous estimates. -/
theorem aggregate (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape) (hβ : 0 < β)
    (hN : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (P : ∀ n, Fin (N n) → Probe Ω V V W) :
    ∀ᵐ x ∂μ, ∀ (J : ℕ → Run Ω V W) (K : ℕ → ℕ) (C : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (P n) (K n)) →
      (∀ᶠ n in atTop, (K n : ℝ) * block β n ≤ C*n) →
      Fits J K (beliefs μ tag tape x) x →
      Tendsto (fun n ↦ totalCost J K (beliefs μ tag tape x) x n / n) atTop (𝓝 0) := by
  filter_upwards [selected μ ht ha P] with x hx
  intro J K C hJ hk he
  apply timing hβ hN hk _ he
  filter_upwards [hx,hJ] with n hn hj
  exact hn _ _ hj

omit [MeasurableSingletonClass V] [MeasurableSingletonClass W] [Countable V] [Countable W]
  [StandardBorelSpace Ω] [Nonempty Ω] in
theorem separate {K : ℕ → ℕ} {b : ℕ → Measure Ω} {J : ℕ → Run Ω V W}
    (h : Tendsto (fun n ↦ totalCost J K b x n / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∑ j ∈ range (K n), |(J n).adjustment b x j|) / n)
        atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (∑ j ∈ range (K n), (J n).surplusCost b x j) / n)
        atTop (𝓝 0) := by
  have he (n j : ℕ) : 0 ≤ (J n).surplusCost b x j := le_max_left _ _
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)) ?_ h
    exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (sum_le_sum fun j _ ↦ le_add_of_nonneg_right (he n j)) (Nat.cast_nonneg _)
  · refine squeeze_zero' (Eventually.of_forall fun n ↦
      div_nonneg (sum_nonneg fun j _ ↦ he n j) (Nat.cast_nonneg _)) ?_ h
    exact Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ ↦ le_add_of_nonneg_left (abs_nonneg _)) (Nat.cast_nonneg _)

end Endpoint

end Angular
end
