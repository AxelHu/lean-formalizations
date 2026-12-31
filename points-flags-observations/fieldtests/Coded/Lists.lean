import Coded.Prior

/-! # Coding a growing family of candidate lists -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real LocalTest
open scoped ENNReal NNReal ProbabilityTheory Topology
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
namespace LocalTest.Masked
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future

section Mix

namespace ListCost

variable {X : Type*} [MeasurableSpace X] {t : ℝ}

/-- Select the scale geometrically, then use the list for that scale. -/
theorem mix (μ : ℕ → Measure X) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (ht : 0 < t) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ (i : ℕ) (s : Set X),
      ENNReal.ofReal ((1-exp (-t)) * exp (-(i:ℝ)*t)) * μ i s ≤ ν s := by
  let q := exp (-t)
  have hq : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have hp : 0 ≤ q := (exp_pos _).le
  let w (i : ℕ) := ENNReal.ofReal ((1-q)*q^i)
  have hw : ∑' i, w i = 1 := by
    unfold w
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (sub_nonneg.mpr hq.le)
      (pow_nonneg hp i)) ((summable_geometric_of_lt_one hp hq).mul_left _),tsum_mul_left,
      tsum_geometric_of_lt_one hp hq,mul_inv_cancel₀ (sub_pos.mpr hq).ne',ENNReal.ofReal_one]
  refine ⟨Measure.sum fun i => w i • μ i,⟨?_⟩,?_⟩
  · simp only [Measure.sum_apply_of_countable,Measure.smul_apply,measure_univ,
      smul_eq_mul,mul_one,hw]
  intro i s
  rw [Measure.sum_apply_of_countable]
  have he : exp (-(i:ℝ)*t) = q^i := by rw [neg_mul,← mul_neg,exp_nat_mul]
  rw [he]
  exact ENNReal.le_tsum i

end ListCost

end Mix

section Pack

namespace ListCost

variable {Ω X B : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    {c : Ω → B} {a : Ω → X} {S : Set Ω} {L : Ω → ℝ} {t : ℝ}

/-- Only a covering count is asserted. Lists can depend on the
observation and need not be nested, canonical or measurably selected. -/
def Packed (S : Set Ω) (c : Ω → B) (a : Ω → X) (L : Ω → ℝ) : Prop :=
  ∀ b : B, ∀ i : ℕ, ∃ F : Finset X, (F.card:ℝ) ≤ exp (i+1:ℝ) ∧
    ∀ w ∈ S, c w = b → L w < (i:ℝ)+1 → a w ∈ F

def overhead (t : ℝ) := 1 - log (1-exp (-t))

theorem overhead_nonneg (ht : 0 < t) : 0 ≤ overhead t := by
  have h := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  exact sub_nonneg.mpr ((log_nonpos h.le (sub_le_self _ (exp_pos _).le)).trans one_pos.le)

theorem Packed.law (hp : Packed S c a L) (ht : 0 < t) (h0 : ∀ w ∈ S, 0 ≤ L w) (b : B) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ∀ w ∈ S, c w = b →
      ENNReal.ofReal (exp (-((1+t)*L w + overhead t))) ≤ ν {a w} := by
  choose F hF hk using hp b
  choose μ hμ hq using fun i => finite (F i) (hF i)
  obtain ⟨ν,hν,h⟩ := mix μ hμ ht
  refine ⟨ν,hν,?_⟩
  intro w hw hc
  let i := ⌊L w⌋₊
  have hx := hk i w hw hc (Nat.lt_floor_add_one _)
  have h1 := (mul_le_mul_of_nonneg_left (hq i _ hx) (zero_le _)).trans (h i {a w})
  have hj := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  apply le_trans _ h1
  rw [← ENNReal.ofReal_mul (mul_pos hj (exp_pos _)).le]
  apply ENNReal.ofReal_le_ofReal
  conv_rhs =>
    lhs
    lhs
    rw [← exp_log hj]
  rw [← exp_add,← exp_add,exp_le_exp]
  have hu : (i:ℝ) ≤ L w := Nat.floor_le (h0 w hw)
  unfold overhead
  nlinarith

end ListCost

end Pack

section Bound

namespace ListCost

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B]
    {r : Measure Ω} [IsProbabilityMeasure r] {c : Ω → B} {a : Ω → X}
    [StandardBorelSpace Ω] [Nonempty Ω] {S : Set Ω} {L : Ω → ℝ} {t : ℝ}

theorem Packed.entropy_le (hp : Packed S c a L) (ht : 0 < t) (h0 : ∀ w ∈ S, 0 ≤ L w)
    (hc : Measurable c) (ha : Measurable a) (hL : Measurable L)
    (hS : MeasurableSet S) (h : ∀ᵐ w ∂r, w ∈ S) :
    entropy r c a ≤ ENNReal.ofReal (1+t) * (∫⁻ w, ENNReal.ofReal (L w) ∂r) +
      ENNReal.ofReal (overhead t) := by
  have hx := pointwise hc ha ((measurable_const.mul hL).add measurable_const) hS h
    (hp.law ht h0)
  apply hx.trans_eq
  rw [← lintegral_const_mul _ hL.ennreal_ofReal]
  conv_rhs =>
    rhs
    rw [← mul_one (ENNReal.ofReal (overhead t)),← measure_univ (μ := r),← lintegral_const]
  rw [← lintegral_add_right _ measurable_const]
  apply lintegral_congr_ae
  filter_upwards [h] with w hw
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (h0 w hw)) (overhead_nonneg ht),
    ENNReal.ofReal_mul (by positivity)]

end ListCost

end Bound

section Log

namespace ListCost

theorem optimize {m : ℝ} (hm : 0 ≤ m) :
    (1+1/(m+1))*m + overhead (1/(m+1)) ≤ m + 2 + log (m+2) := by
  let t := 1/(m+1)
  have ht : 0 < t := by unfold t; positivity
  have hj : (m+2)⁻¹ ≤ 1-exp (-t) := by
    have h1 := inv_anti₀ (show 0 < t+1 by positivity) (add_one_le_exp t)
    rw [exp_neg]
    have h2 : (m+2)⁻¹ = 1-(t+1)⁻¹ := by
      unfold t
      field_simp
      ring
    exact h2.trans_le (sub_le_sub_left h1 _)
  have h := Real.log_le_log (by positivity) hj
  rw [Real.log_inv] at h
  have he : t*m ≤ 1 := by
    rw [mul_comm]
    unfold t
    field_simp
    linarith
  change (1+t)*m + overhead t ≤ _
  unfold overhead
  linarith

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B]
    {r : Measure Ω} [IsProbabilityMeasure r] {c : Ω → B} {a : Ω → X}
    [StandardBorelSpace Ω] [Nonempty Ω] {S : Set Ω} {L : Ω → ℝ}

/-- A first moment pays the log list size and a logarithmic overhead.
The alphabet itself may be uncountable, with uncountably many different lists. -/
theorem Packed.logarithmic (hp : Packed S c a L) (h0 : ∀ w ∈ S, 0 ≤ L w)
    (hc : Measurable c) (ha : Measurable a) (hL : Measurable L)
    (hS : MeasurableSet S) (h : ∀ᵐ w ∂r, w ∈ S)
    {m : ℝ} (hm : 0 ≤ m) (he : (∫⁻ w, ENNReal.ofReal (L w) ∂r) ≤ ENNReal.ofReal m) :
    entropy r c a ≤ ENNReal.ofReal (m + 2 + log (m+2)) := by
  have ht : 0 < 1/(m+1) := by positivity
  apply (hp.entropy_le ht h0 hc ha hL hS h).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left he (zero_le _)) _).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
    (by positivity) (overhead_nonneg ht)]
  exact ENNReal.ofReal_le_ofReal (optimize hm)

end ListCost

end Log

section Small

namespace ListCost

variable {Ω X B : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace B]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B]
    {r : Measure Ω} [IsProbabilityMeasure r] {c : Ω → B} {a : Ω → X}
    [StandardBorelSpace Ω] [Nonempty Ω] {S : Set Ω} {L : Ω → ℝ}

def Small (r : Measure Ω) (c : Ω → B) (a : Ω → X) (q : ℝ) : Prop :=
  ∃ (L : Ω → ℝ) (S : Set Ω), Packed S c a L ∧ (∀ w ∈ S, 0 ≤ L w) ∧ Measurable L ∧
    MeasurableSet S ∧ (∀ᵐ w ∂r, w ∈ S) ∧ (∫⁻ w, ENNReal.ofReal (L w) ∂r) ≤ ENNReal.ofReal q

theorem Small.upper (hc : Measurable c) (ha : Measurable a) {q : ℝ} (hq : 0 ≤ q)
    (h : Small r c a q) :
    entropy r c a ≤ ENNReal.ofReal (2*q + overhead 1) := by
  obtain ⟨f,U,hp,h0,hf,hU,hae,he⟩ := h
  apply (hp.entropy_le one_pos h0 hc ha hf hU hae).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left he (zero_le _)) _).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add
    (by positivity) (overhead_nonneg one_pos)]
  norm_num

theorem Small.rate (hc : Measurable c) (ha : Measurable a) {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hn : overhead 1 / (ε/4) ≤ n) (h : Small r c a ((n:ℝ)*(ε/8))) :
    entropy r c a ≤ n • ENNReal.ofReal (ε/2) := by
  apply (h.upper hc ha (by positivity)).trans
  rw [← ENNReal.ofReal_nsmul,nsmul_eq_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith [(div_le_iff₀ (by positivity : 0 < ε/4)).mp hn])

end ListCost

end Small

end LocalTest.Masked
end
