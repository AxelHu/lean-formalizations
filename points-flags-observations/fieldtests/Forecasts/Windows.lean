import Forecasts.Experiments

/-! # Lower estimates for a finer mesh and selected tests -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Surprisal

variable {Ω U W : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace W]
    {R Q : Ω → U} {x : Ω} {ρ : Measure Ω} {b : ℕ → Measure Ω}
    {J : Run Ω U W} {i k j : ℕ} {t : ℝ}

omit [MeasurableSpace U] in
lemma zero_price (ρ : Measure Ω) [IsProbabilityMeasure ρ] (R : Ω → U) (x : Ω) :
    0 ≤ loss ρ R x := by
  have h : cell ρ R (R x) ≤ 1 := prob_le_one
  have h₁ := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_one] at h₁
  exact neg_nonneg.mpr (log_nonpos ENNReal.toReal_nonneg h₁)

omit [MeasurableSpace U] in
lemma extra_low [IsProbabilityMeasure ρ] (h : seen ρ (pair R Q) x) :
    loss ρ Q x - loss ρ R x ≤ extra ρ R Q x := by
  have he : cell ρ (pair R Q) (pair R Q x) ≤ cell ρ Q (Q x) :=
    measure_mono (fun _ h ↦ congrArg Prod.snd h)
  unfold extra
  refine sub_le_sub ?_ le_rfl
  exact neg_le_neg (log_le_log (ENNReal.toReal_pos h (measure_ne_top _ _))
    (ENNReal.toReal_mono (measure_ne_top _ _) he))

lemma fine_lower [∀ i, IsProbabilityMeasure (b i)] (h : J.Passed b x t j) (k : ℕ) :
    loss (b (J.time j)) (J.mesh (j+J.lag)) x - loss (b k) (J.mesh (j+J.lag)) x -
      loss (b (J.time j)) (J.mesh j) x ≤ J.advance b x j :=
  le_trans (sub_le_sub (sub_le_self _ (zero_price _ _ _)) le_rfl) (extra_low h.full.new)

end Surprisal

section Select

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {z : Ω → Z} {Q : Ω → U}
variable [MetricSpace Z] [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace A] [Nonempty A]
    {l n : ℕ} {P : Fin l → Panel Ω Y A Z U}
    {C t B e : ℝ} {f : Ω → ℝ} {x : Ω}

/-- The index of a trial may be selected separately on each path. -/
def Traces (P : Fin l → Panel Ω Y A Z U) (v : Ω → Y) (z : Ω → Z) (a : Ω → A)
    (T : Ω → Ω) (x : Ω) (i k : ℕ) (Q : Ω → U) (e : ℝ) :=
  ∃ j, (P j).start = i ∧ (P j).stop = k ∧ (P j).label = Q ∧
    (P j).miss v z a T x ≤ e

def Available (P : Fin l → Panel Ω Y A Z U) (μ : Measure Ω) (v : Ω → Y) (z : Ω → Z)
    (a : Ω → A) (T : Ω → Ω) (i k : ℕ) (Q : Ω → U) :=
  ∃ j, (P j).start = i ∧ (P j).stop = k ∧ (P j).label = Q ∧ (P j).readable μ v z a T

def surprise (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Ω → Y) (a : Ω → A)
    (T : Ω → Ω) (x : Ω) (Q : Ω → U) (i : ℕ) :=
  loss (belief μ v (tape T a) i x) Q x

theorem Traces.lower (h : Traces P v z a T x i k Q e) (hC : 0 ≤ C)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) :
    Orbit.score T f k x - Orbit.score T f i x - C*e - t ≤
      surprise μ v a T x Q i - surprise μ v a T x Q k := by
  obtain ⟨j,rfl,rfl,rfl,hm⟩ := h
  refine le_trans ?_ (hp j).1
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hC) _) le_rfl

theorem Available.upper (h : Available P μ v z a T i k Q)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) :
    surprise μ v a T x Q i - surprise μ v a T x Q k ≤
      Orbit.score T (reading μ v z a) k x - Orbit.score T (reading μ v z a) i x + t := by
  obtain ⟨j,rfl,rfl,rfl,he⟩ := h
  exact (hp j).2 he

theorem Traces.start (h : Traces P v z a T x 0 k Q e) (hC : 0 ≤ C)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) :
    -(C*e+t) ≤ surprise μ v a T x Q 0 - Orbit.score T f k x := by
  have h₁ := h.lower hC hp
  have h₂ : 0 ≤ surprise μ v a T x Q k := zero_price _ _ _
  have h₀ : Orbit.score T f 0 x = 0 := by simp [Orbit.score]
  linarith only [h₀,h₁,h₂]

end Select

end Forecasts
end
