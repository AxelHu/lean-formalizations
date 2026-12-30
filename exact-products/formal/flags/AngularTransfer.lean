import AngularCosts

/-! A pathwise little-o criterion uniform over all legal choices
of the times, rounded profiles and labels. -/

noncomputable section
namespace FlagRecovery.Charge.Window
open MeasureTheory Filter Real Finset
open scoped Topology

variable {Ω B I J : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {μ : Measure Ω} {T : ℕ → Type*} [∀ n, Fintype (T n)]

theorem path_limit (L : ℕ) (p : ℕ → ℕ → Window) (k : ℕ → ℕ) (h : ℕ → ℝ)
    (tests : ∀ᶠ n in atTop, 0 ≤ h n ∧ ∀ j < k n, (p n j).Estimates (h n))
    (small : Tendsto (fun n => (k n:ℝ)*h n / n) atTop (𝓝 0))
    (book : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ E d : ℝ,
       E ≤ η*n ∧ k n*d ≤ η*n ∧ Nonempty (Accounting (p n) L (k n) E d)) :
    Tendsto (fun n => (∑ j ∈ range (k n), (p n j).loss) / n) atTop (𝓝 0) := by
  have g : ∀ n, 0 ≤ ∑ j ∈ range (k n), (p n j).loss :=
    fun _ => sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (le_max_right _ _)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (g n) (by positivity))
  intro ε he
  let η := ε / (4*L + 10 : ℝ)
  have ηp : 0 < η := by unfold η; positivity
  have eq : η * (4*L+10 : ℝ) = ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [tests, small.eventually (gt_mem_nhds ηp), book η ηp,
    eventually_gt_atTop 0] with n ht hs hb hn
  obtain ⟨E,d,e,u,⟨a⟩⟩ := hb
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have y : (k n:ℝ)*h n < η*n := (div_lt_iff₀ np).mp hs
  rw [div_lt_iff₀ np]
  linarith only [total_loss a ht.2 ht.1, y,u,
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) L),
    congrArg (fun t => t*(n:ℝ)) eq, mul_pos ηp np]

/-- The exceptional null set precedes the grid and all selections.
The geometric input is the three local bounds and the endpoint
comparisons in Accounting. -/
theorem all_choices (r : Fin 4 → ∀ n, T n → Trial μ B I J) :
    ∀ᵐ x ∂μ, ∀ (L : ℕ) (p : ℕ → ℕ → Window) (k : ℕ → ℕ),
      (∀ᶠ n in atTop, ∀ j < k n,
        ∃ i : T n, (p n j).Matches (fun t => (r t n i).value x)) →
      Tendsto (fun n => (k n:ℝ)*logFee n (Fintype.card (T n)) / n) atTop (𝓝 0) →
      (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ E d : ℝ,
        E ≤ η*n ∧ k n*d ≤ η*n ∧ Nonempty (Accounting (p n) L (k n) E d)) →
      Tendsto (fun n => (∑ j ∈ range (k n), (p n j).loss) / n) atTop (𝓝 0) := by
  filter_upwards [comparisons r] with x hx
  intro L p k pick small book
  refine path_limit L p k _ ?_ small book
  filter_upwards [hx,pick] with n hn hp
  refine ⟨fee_nonneg _ _, fun j hj => ?_⟩
  obtain ⟨i,h⟩ := hp j hj
  exact hn i _ h

end FlagRecovery.Charge.Window
