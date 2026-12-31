import Ranks.Marks

/-! # Unnormalized prices of retained samples -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Charge

variable {Ω Λ : Type*} [MeasurableSpace Ω] [Countable Λ] {μ : Measure Ω}

def fibre (c : Ω → Λ) (E : Set Ω) (b : Λ) := E ∩ {x | c x = b}

def price (μ : Measure Ω) (c : Ω → Λ) (E : Set Ω) (b : Λ) : ℝ≥0∞ :=
  μ (fibre c E b)

/-- A sample pays for any proposed list of weights. Measurability of the
retention event, the sample label or the exceptional set is unnecessary. -/
lemma overcharge (μ : Measure Ω) (c : Ω → Λ) (E : Set Ω) (w : Λ → ℝ≥0∞) (a : ℝ≥0∞) :
    μ {x | x ∈ E ∧ price μ c E (c x) < a * w (c x)} ≤ a * ∑' b, w b := by
  let F (b : Λ) := if price μ c E b < a * w b then fibre c E b else ∅
  have h (b : Λ) : μ (F b) ≤ a * w b := by
    unfold F
    split
    · exact le_of_lt ‹price μ c E b < _›
    · simp
  rw [← ENNReal.tsum_mul_left]
  refine (measure_mono ?_).trans ((measure_iUnion_le F).trans (ENNReal.tsum_le_tsum h))
  intro x hx
  exact mem_iUnion.mpr ⟨c x,by rw [show F (c x) = _ from if_pos hx.2]; exact ⟨hx.1,rfl⟩⟩

theorem charged (μ : Measure Ω) (c : ℕ → Ω → Λ) (E : ℕ → Set Ω)
    (w : ℕ → Λ → ℝ≥0∞) (a : ℕ → ℝ≥0∞)
    (h : ∑' n, a n * ∑' b, w n b ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ E n → a n * w n (c n x) ≤ price μ (c n) (E n) (c n x) := by
  have hu := ae_eventually_notMem
    (ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i ↦ overcharge μ (c i) (E i) (w i) (a i)))
  filter_upwards [hu] with x hx
  filter_upwards [hx] with n hn
  exact fun h' ↦ le_of_not_gt fun hh ↦ hn ⟨h',hh⟩

lemma total {c : Ω → Λ} {E : Set Ω} (hc : ∀ b, MeasurableSet {x | c x = b})
    (hE : MeasurableSet E) : ∑' b, price μ c E b = μ E := by
  have h : Pairwise (Function.onFun Disjoint (fibre c E)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (hi.2.symm.trans hj.2)
  unfold price
  rw [← measure_iUnion h (fun i ↦ hE.inter (hc i))]
  congr 1
  ext x
  exact ⟨fun hx ↦ (mem_iUnion.mp hx).elim fun _ h' ↦ h'.1,
    fun hx ↦ mem_iUnion.mpr ⟨c x,hx,rfl⟩⟩

end Charge

section Allowance

variable {Ω Λ : Type*} [MeasurableSpace Ω] [Countable Λ] {μ : Measure Ω}

/-- A mass at normalized exponent s. -/
def amount (s : ℝ) (n : ℕ) := ENNReal.ofReal (exp (-s*n))

theorem amount_total {s : ℝ} (hs : 0 < s) : ∑' n, amount s n ≠ ∞ := by
  have he (n : ℕ) : amount s n = (ENNReal.ofReal (exp (-s))) ^ n := by
    rw [amount,mul_comm,exp_nat_mul,ENNReal.ofReal_pow (exp_pos _).le]
  simp_rw [he]
  rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  have h : ENNReal.ofReal (exp (-s)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  exact (tsub_pos_of_lt h).ne'

lemma amount_mul (s t : ℝ) (n : ℕ) :
    amount s n * amount t n = amount (s+t) n := by
  unfold amount
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,neg_add,add_mul]

theorem uniform (μ : Measure Ω) (c : ℕ → Ω → Λ) (E : ℕ → Set Ω)
    (w : ℕ → Λ → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ∞) (hw : ∀ n, ∑' b, w n b ≤ C)
    {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ E n →
      amount s n * w n (c n x) ≤ price μ (c n) (E n) (c n x) := by
  apply charged
  refine ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (hw n) (amount s n))
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top (amount_total hs) hC

end Allowance

end Readings
end
