import Forecasts.Experiments

/-! # Uniform scores for local experiments at all scales -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Batch

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : Y × Z → U}
variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable {N : ℕ → ℕ} {x : Ω} {f : Ω → ℝ} {C : ℝ}

omit [StandardBorelSpace Y] [StandardBorelSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [Countable U] [MeasurableSingletonClass U] in
lemma finite_trials {l : ℕ} (P : Fin l → Panel Ω Y A Z U)
    (t : ℝ) (h : ∀ P : Panel Ω Y A Z U, ∀ t : ℝ,
      μ {x | ¬P.valid μ v z a T f C t x} ≤ 4 * mass (-t)) :
    μ {x | ¬∀ i, (P i).valid μ v z a T f C t x} ≤ (l:ℝ≥0∞) * (4 * mass (-t)) := by
  have he : {x | ¬∀ i, (P i).valid μ v z a T f C t x} =
      ⋃ i, {x | ¬(P i).valid μ v z a T f C t x} := by
    ext x
    simp
  rw [he]
  apply (measure_iUnion_fintype_le μ _).trans
  exact (Finset.sum_le_sum fun i _ ↦ h (P i) t).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem menu (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (ht : Ergodic T μ)
    (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) {c : ℝ} (hc : c < (info μ v z a).toReal) :
    ∃ (f : Ω → ℝ) (C : ℝ), c < (∫ x, f x ∂μ) ∧ 0 ≤ C ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ Orbit.score T f n x / n) atTop (𝓝 (∫ x, f x ∂μ)) ∧
      ∀ᶠ n in atTop, ∀ i, (P n i).valid μ v z a T f C (priceAt n (N n)) x := by
  obtain ⟨f,C,hm,hf,he,hC,h⟩ := panels (U := U) D E hi hc
  have hu := ae_eventually_notMem (ne_top_of_le_ne_top (test_summable N)
    (ENNReal.tsum_le_tsum fun n ↦ finite_trials (P n) (priceAt n (N n)) h))
  refine ⟨f,C,he,hC,?_⟩
  filter_upwards [Orbit.limit ht hm hf,hu] with x hx h'
  exact ⟨hx,by simpa only [mem_setOf_eq,not_not] using h'⟩

end Batch

section Common

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [StandardBorelSpace Ω] [Nonempty Ω] [StandardBorelSpace A] [Nonempty A]
    [StandardBorelSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    {z : Ω → Z} {s : ℝ}
variable {U : Type*} [MeasurableSpace U] [MeasurableSingletonClass U] [Countable U]
    {Q : Ω → U} {q : Y × Z → U}
variable [MetricSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
variable {N : ℕ → ℕ} {x : Ω} {f : Ω → ℝ} {C : ℝ}

structure Trends (H S : ℕ → ℝ) (w d ε : ℝ) (n : ℕ) : Prop where
  upper : ∀ i : ℕ, (i:ℝ) ≤ d*n → H i ≤ w*i + ε*n
  lower : ∀ i : ℕ, (i:ℝ) ≤ d*n → w*i - ε*n ≤ S i

/-- The score may be selected after the data, but once accuracy is fixed
the same score is used for every window and every scale. -/
theorem common (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (ht : Ergodic T μ)
    (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) :
    ∀ᵐ x ∂μ, ∀ d ε : ℝ, 0 ≤ d → 0 < ε → ∃ (f : Ω → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ n in atTop,
        Trends (fun j ↦ Orbit.score T (reading μ v z a) j x) (fun j ↦ Orbit.score T f j x)
          (info μ v z a).toReal d ε n ∧
        ∀ i, (P n i).valid μ v z a T f C (priceAt n (N n)) x := by
  let w := (info μ v z a).toReal
  have h (k : ℕ) := menu D E hi ht P
    (c := w - 1/((k:ℝ)+1)) (sub_lt_self _ (by positivity))
  choose g K hk hK hgood using h
  obtain ⟨hm,hh,h₀⟩ := characteristics (z := z) D.observable E.observable.snd D.letter hi
  have hb := Orbit.limit ht hm hh
  rw [h₀] at hb
  filter_upwards [hb,ae_all_iff.mpr hgood] with x hx hu
  intro d ε hd he
  have hε : 0 < ε/(d+1) := by positivity
  obtain ⟨k,hk'⟩ := exists_nat_one_div_lt hε
  have hlow : w - ε/(d+1) ≤ ∫ y, g k y ∂μ :=
    (sub_le_sub_left hk'.le _).trans (hk k).le
  refine ⟨g k,K k,hK k,?_⟩
  filter_upwards [uniform_prefix hx hd he,uniform_prefix (hu k).1 hd hε,(hu k).2] with n h₁ h₂ h₃
  refine ⟨⟨fun i h ↦ ?_,fun i h ↦ ?_⟩,h₃⟩
  · linarith only [(abs_le.mp (h₁ i h)).2]
  have h₄ := mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α := ℝ) i)
  have h₅ := congrArg (fun z : ℝ ↦ z*n) (div_mul_cancel₀ ε (by positivity : d+1 ≠ 0))
  unfold w at h₄
  dsimp only at h₅
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h hε.le,(abs_le.mp (h₂ i h)).1]

end Common

end Forecasts
end
