import Descent.Experiments

/-! # Uniform thresholding and annular tests on the step alphabet -/

noncomputable section
open Filter Real Set
open scoped Topology
namespace LocalTest.Masked.Descent
open MeasureTheory ProbabilityTheory InformationTheory LocalTest
open scoped ENNReal NNReal ProbabilityTheory
open FlagRecovery.Decoder FlagRecovery.PositionTail FlagRecovery.Decoder.PairCost
open FlagRecovery.Barrier.Address FlagRecovery.PositionTail.Mask FlagRecovery.Stopped
open ExactA.Strict ExactA.Strict.Future
open LocalTest.Masked.Atlas
open LocalTest.Masked.Typical

section Threshold

/-- The set is chosen once for all the input laws. Bounds in the
integrated experiment therefore remain simultaneous in the parameter. -/
theorem threshold {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] {E : Set (X × Z)} (hE : MeasurableSet E)
    {a : ℝ} (ha : 0 ≤ a) : ∃ F : Set X, MeasurableSet F ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν →
        a * ν.real F ≤ (ν ⊗ₘ κ).real E ∧ (ν ⊗ₘ κ).real E ≤ a + ν.real F := by
  let w (x : X) := κ x (Prod.mk x ⁻¹' E)
  let F := {x | ENNReal.ofReal a ≤ w x}
  have hF : MeasurableSet F :=
    measurableSet_le measurable_const (Kernel.measurable_kernel_prodMk_left hE)
  refine ⟨F,hF,?_⟩
  intro ν hν
  have h₁ : ENNReal.ofReal a * ν F ≤ (ν ⊗ₘ κ) E := by
    rw [← lintegral_indicator_const hF,Measure.compProd_apply hE]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx]
      exact hx
    rw [indicator_of_notMem hx]
    exact zero_le _
  have h₂ : (ν ⊗ₘ κ) E ≤ ENNReal.ofReal a + ν F := by
    rw [Measure.compProd_apply hE]
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal a + F.indicator (fun _ => (1:ℝ≥0∞)) x ∂ν := by
        apply lintegral_mono
        intro x
        dsimp only
        by_cases hx : x ∈ F
        · rw [indicator_of_mem hx]
          exact (prob_le_one (μ := κ x)).trans (le_add_of_nonneg_left (zero_le _))
        rw [indicator_of_notMem hx,add_zero]
        exact le_of_not_ge hx
      _ = _ := by
        rw [lintegral_add_left measurable_const,lintegral_const,lintegral_indicator_const hF]
        simp
  have h₁' := ENNReal.toReal_mono (measure_ne_top _ _) h₁
  have h₂' := ENNReal.toReal_mono (by finiteness) h₂
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at h₁'
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_ofReal ha] at h₂'
  exact ⟨h₁',h₂'⟩

end Threshold

section Accept

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}
variable [StandardBorelSpace A] [Nonempty A] {k : ℕ}
/-- Use a single conditional randomisation, then threshold once, for
all possible products. This also works away from the equivariant setting. -/
theorem transfer_test (hL : MeasurePreserving L p q) (hv : Measurable v)
    (hy : Measurable y) (he : ∀ᵐ w ∂iid p, v w = y (steps L w))
    {E : Set ((Fin k → A) × Y)} (hE : MeasurableSet E) {a : ℝ} (ha : 0 ≤ a) :
    ∃ F : Set ((Fin k → G) × Y), MeasurableSet F ∧ ∀ g : G,
      a * (row q G hy k g).real F ≤ (row p G hv k g).real E ∧
      (row p G hv k g).real E ≤ a + (row q G hy k g).real F := by
  obtain ⟨F,hF,h⟩ := threshold (redraw (Y := Y) p L k) (restore_meas hE) ha
  refine ⟨F,hF,?_⟩
  intro g
  rw [simulate hL hv hy he k g]
  simp only [Measure.real_def,Measure.map_apply restore_meas hE]
  exact h (row q G hy k g) inferInstance

/-- The loss from converting a bounded score to a deterministic test
can be absorbed by any strictly smaller exponent. -/
theorem absorb {γ γ' a : ℝ} (hg : γ' < γ) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, (2:ℝ)^(-(γ*i)) ≤ a * (2:ℝ)^(-(γ'*i)) := by
  have hp : 0 < (γ - γ') * log 2 := mul_pos (sub_pos.mpr hg) (log_pos (by norm_num))
  filter_upwards [grows hp a⁻¹] with i hi
  have he : 1 ≤ a * exp (i * ((γ-γ') * log 2)) := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ ha).mp hi
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_right he (exp_pos (log 2 * -(γ*i))).le
  rw [one_mul,mul_assoc,← exp_add,
    show (i:ℝ) * ((γ-γ') * log 2) + log 2 * -(γ*i) = log 2 * -(γ'*i) by ring] at h
  exact h

end Accept

section Rings

variable {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
    {p : Measure A} [IsProbabilityMeasure p] {q : Measure G} [IsProbabilityMeasure q]
    {L : A → G}
variable {Y : Type*} [MeasurableSpace Y] {y : (ℕ → G) → Y}
variable [Group G] [MulAction G Y] [MeasurableSMul₂ G Y] {v : (ℕ → A) → Y}
variable [StandardBorelSpace A] [Nonempty A] {k : ℕ}
variable {I : Type*} [Fintype I] [DecidableEq I] {g : G → Basis I}
    {T : Set A} {hv : Measurable v} {hy : Measurable y} {u : Parameters}
omit [MeasurableSpace G] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] in
/-- The sets of possible products agree, including the empty word. -/
theorem products (L : A → G) (T : Set A) (n : ℕ) :
    position id '' words (L '' T) n = position L '' words T n := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    choose a ha ha' using (show ∀ i, ∃ u ∈ T, L u = w i from hw)
    have he : w = packet L n a := funext fun i => (ha' i).symm
    rw [he]
    exact ⟨a,ha,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨packet L n w,fun i => ⟨w i,hw i,rfl⟩,rfl⟩

/-- Replacing raw future letters by future steps in the same annular
experiment. Only the success threshold, miss exponent and first tested
depth change. No extra letters are used. -/
theorem rings_step (hL : MeasurePreserving L p q)
    (he : ∀ᵐ w ∂iid p, v w = y (steps L w))
    (h : Rings g p L T hv u) (hy : Measurable y) :
    ∃ u' : Parameters, Rings g q id (L '' T) hy u' := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (absorb (half_lt_self u.decay) (half_pos u.success))
  let u' : Parameters := ⟨u.D,u.b/2,u.γ/2,u.τ,max u.first N,
    half_pos u.success,half_pos u.decay,u.gap⟩
  refine ⟨u',⟨(half_le_self u.success.le).trans h.hit,h.dimension,?_⟩⟩
  obtain ⟨a,k,C,hC,ha,ha',hk,ht⟩ := h.scales
  refine ⟨a,k,C,hC,ha,ha',hk,?_⟩
  filter_upwards [ht] with l hl
  intro n
  rw [products]
  intro j x hx i hi hi'
  obtain ⟨hi₀,hi₁⟩ := max_le_iff.mp (show max u.first N ≤ i from hi)
  obtain ⟨E,hE,h₁,h₂⟩ := hl n j x hx i hi₀ hi'
  obtain ⟨F,hF,hg⟩ := transfer_test hL hv hy he hE (half_pos u.success).le
  refine ⟨F,hF,?_,?_⟩
  · intro z hz hc
    have h' := (h₁ z hz hc).trans (hg z).2
    change u.b/2 ≤ _
    linarith
  intro z hz hlo hhi
  exact le_of_mul_le_mul_left (((hg z).1.trans (h₂ z hz hlo hhi)).trans (hN _ hi₁))
    (half_pos u.success)

end Rings

end LocalTest.Masked.Descent
end
