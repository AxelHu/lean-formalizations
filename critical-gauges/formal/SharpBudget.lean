import SharpFresh

/-!
## A second moment at a stopping time

The event that the next letter is needed is observable *before* that
letter is drawn. The stopped sum therefore needs only the second moment of
one letter, even if the stopping rule depends on the cost of each past letter.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

theorem weighted_square {b : ℕ → ℝ} (pos : ∀ i, 0 < b i)
    (sum : Summable b) (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, f i)^2 ≤ (∑' i, b i) * ∑ i ∈ range n, (f i)^2 / b i := by
  let u (i) := Real.sqrt (b i)
  have up (i) : 0 < u i := Real.sqrt_pos.mpr (pos i)
  have a (i) : u i * (f i / u i) = f i := mul_div_cancel₀ _ (up i).ne'
  have s (i) : u i ^ 2 = b i := Real.sq_sqrt (pos i).le
  have d := sum_mul_sq_le_sq_mul_sq (range n) u (fun i => f i / u i)
  simp only [a,div_pow,s] at d
  exact d.trans (mul_le_mul_of_nonneg_right
    (sum.sum_le_tsum _ fun i _ => (pos i).le)
    (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (pos i).le))

variable {I : Type*} [MeasurableSpace I] {p : Measure I} [IsProbabilityMeasure p]
    {A : ℕ → Set (ℕ → I)} {b : ℕ → ℝ} {τ : (ℕ → I) → ℕ} {m : I → ℝ}

/-- One deterministic majorant of the square root of the survival tail. -/
structure Tail (p : Measure I) [IsProbabilityMeasure p] (A : ℕ → Set (ℕ → I))
    (b : ℕ → ℝ) : Prop where
  past : ∀ i, PastEvent (A i) i
  pos : ∀ i, 0 < b i
  summable : Summable b
  bound : ∀ i, iid p (A i) ≤ ENNReal.ofReal ((b i)^2)

def term (A : ℕ → Set (ℕ → I)) (b : ℕ → ℝ) (m : I → ℝ) (i : ℕ) :=
  (A i).indicator fun u => ENNReal.ofReal ((m (u i))^2 / b i)

theorem Tail.term_ae (h : Tail p A b) (hm : Measurable m) (i : ℕ) :
    AEMeasurable (term A b m i) (iid p) := by
  apply Measurable.aemeasurable
  exact Measurable.indicator (by fun_prop) (h.past i).measurable

theorem Tail.term_bound (h : Tail p A b) (hm : Measurable m) (i : ℕ) :
    (∫⁻ u, term A b m i u ∂iid p) ≤
      ENNReal.ofReal (b i) * ∫⁻ y, ENNReal.ofReal ((m y)^2) ∂p := by
  have pos := h.pos i
  rw [term,lintegral_indicator (h.past i).measurable]
  rw [fresh_integral p (h.past i) (f := fun y => ENNReal.ofReal ((m y)^2/b i)) (by fun_prop)]
  have step (x : I) : ENNReal.ofReal ((m x)^2 / b i) =
      ENNReal.ofReal ((b i)⁻¹) * ENNReal.ofReal ((m x)^2) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  simp_rw [step]
  rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc]
  refine mul_le_mul_left ?_ _
  refine (mul_le_mul_left (h.bound i) _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), sq, mul_assoc, mul_inv_cancel₀ pos.ne', mul_one]

def stopped (m : I → ℝ) (τ : (ℕ → I) → ℕ) (u : ℕ → I) :=
  ∑ i ∈ range (τ u), m (u i)

theorem measurable_stopped (hm : Measurable m) (ht : Measurable τ) :
    Measurable (stopped m τ) := by
  have f (n : ℕ) : Measurable (fun u : ℕ → I => ∑ i ∈ range n, m (u i)) := by
    exact Finset.measurable_fun_sum _ fun i _ => hm.comp (measurable_pi_apply _)
  let g := fun t : (ℕ → I) × ℕ => ∑ i ∈ range t.2, m (t.1 i)
  have mg : Measurable g := measurable_from_prod_countable_left f
  exact mg.comp (measurable_id.prodMk ht)

theorem Tail.stopped_square (h : Tail p A b) (hm : Measurable m) (ht : Measurable τ)
    (used : ∀ u i, i < τ u → u ∈ A i)
    (sq : Integrable (fun x => (m x)^2) p) :
    Integrable (fun u => (stopped m τ u)^2) (iid p) := by
  let C := ∑' i, b i
  have c : 0 ≤ C := tsum_nonneg fun i => (h.pos i).le
  have d : (∫⁻ y, ENNReal.ofReal ((m y)^2) ∂p) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mp sq.2
  refine ⟨((measurable_stopped hm ht).pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  have bound (u : ℕ → I) : ENNReal.ofReal ((stopped m τ u)^2) ≤
      ENNReal.ofReal C * ∑' i, term A b m i u := by
    refine (ENNReal.ofReal_le_ofReal (weighted_square h.pos h.summable
      (fun i => m (u i)) (τ u))).trans ?_
    rw [ENNReal.ofReal_mul c,ENNReal.ofReal_sum_of_nonneg
      (fun i _ => div_nonneg (sq_nonneg _) (h.pos i).le)]
    gcongr
    refine le_trans ?_ (ENNReal.sum_le_tsum (f := fun i => term A b m i u) (range (τ u)))
    apply sum_le_sum
    intro i hi
    rw [term, Set.indicator_of_mem (used u i (mem_range.mp hi))]
  refine lt_of_le_of_lt (lintegral_mono bound) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_tsum (h.term_ae hm)]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (h.term_bound hm)) ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
    (fun i => (h.pos i).le) h.summable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top d

end FlagRecovery.Barrier.Passage.Sharp
end
