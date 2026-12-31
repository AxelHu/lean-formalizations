import Forecasts.Grid

/-! # Angular transfer under aggregate estimation error -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Budget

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
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {N R K : ℕ → ℕ} {x : Ω} {d : ℝ} {L : ℕ}
    {P : ∀ n, Fin (N n) → Panel Ω Y A Z U}
    {J : ℕ → Run Ω U W}

open Finset

def Small (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω) (x : Ω)
    (J : ℕ → Run Ω U W) (K : ℕ → ℕ) (d : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ (B : ℝ) (err : ℕ → ℝ),
    Grid (P n) μ v z a T x (J n) (K n) n d B err ∧
    0 ≤ B ∧ B ≤ δ*n ∧ (∑ j ∈ range (K n), err j) ≤ δ*n ∧
    (∑ j ∈ range (K n), rowCost (J n) (beliefs μ v (tape T a) x) x j) ≤ δ*n

lemma allowance {l n : ℕ} {C B F G R t δ : ℝ} (hl : l ≤ L)
    (hd : 0 < δ) (hc : 0 ≤ C) (hb : B ≤ δ/(1+C)*n)
    (hf : F ≤ δ/(1+C)*n) (hg : G ≤ δ*n) (hr : R ≤ δ*n) (ht : t ≤ δ*n) :
    4*l*((1+C)*B+2*δ*n+t) + G + 2*C*F + R ≤ (16*L+4)*δ*n := by
  have hp : 0 < 1+C := by positivity
  have hh : (1+C)*(δ/(1+C)*n) = δ*n := by
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
  have h₁ := mul_le_mul_of_nonneg_left hb hp.le
  have h₂ := mul_le_mul_of_nonneg_left hf hc
  have h₃ : C*F ≤ δ*n := by
    linarith only [hh,h₂,show 0 ≤ δ/(1+C)*n by positivity]
  have h₄ : (1+C)*B+2*δ*n+t ≤ 4*δ*n := by linarith only [hh,h₁,ht]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 4*l by positivity)
  have h₆ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl)
    (show (0:ℝ) ≤ 16*δ*n by positivity)
  linarith only [h₃,h₅,h₆,hg,hr]

end Budget

section Sum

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
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]
    {N R K : ℕ → ℕ} {x : Ω} {d : ℝ} {L : ℕ}
    {P : ∀ n, Fin (N n) → Panel Ω Y A Z U}
    {J : ℕ → Run Ω U W}

open Finset

def Light (N R K : ℕ → ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    priceAt n (N n) ≤ δ*n ∧
    K n * (2*priceAt n (N n) + 3*priceAt n (R n)) ≤ δ*n

/-- The short rows require no pointwise ergodic rate. They can have
different lengths and arbitrary allocation of prediction error. -/
theorem transfer (D : Record μ v T a) (E : Record μ (pair v z) T a)
    (hi : info μ v z a ≠ ∞) (ht : Ergodic T μ)
    (P : ∀ n, Fin (N n) → Panel Ω Y A Z U) (A' : ∀ n, Fin (R n) → Probe Ω U U W) :
    ∀ᵐ x ∂μ, ∀ (J : ℕ → Run Ω U W) (K : ℕ → ℕ) (L : ℕ) (d : ℝ),
      (∀ᶠ n in atTop, (J n).allowed (A' n) (K n)) →
      (∀ᶠ n in atTop, (J n).lag ≤ L) →
      0 ≤ d → Light N R K → Small P μ v z a T x J K d →
      Tendsto (fun n ↦ totalCost J K (beliefs μ v (tape T a) x) x n / n) atTop (𝓝 0) := by
  filter_upwards [common D E hi ht P,
    selected μ D.observable (measurable_tape D.shift D.letter) A'] with x hx hp
  intro J K L d hA hL hd hl hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (16*L+5)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨f,C,hC,hf⟩ := hx d δ hd hδ
  have he : 0 < δ/(1+C) := by positivity
  have he' : δ/(1+C) ≤ δ := div_le_self hδ.le (by linarith only [hC])
  filter_upwards [hf,hp,hA,hL,hl δ hδ,hs _ he,eventually_gt_atTop 0] with n h₀ h₁ h₂ h₃ h₄ h₅ hn
  obtain ⟨B,err,hg,hB,hb,hm,hr⟩ := h₅
  have h := hg.sum h₀.1 h₀.2 hC hB hδ.le (price_nn _ _) (h₁ _ _ h₂)
  have hn' : (0:ℝ) < n := by positivity
  have hbound := h.trans (allowance h₃ hδ hC hb hm
    (hr.trans (mul_le_mul_of_nonneg_right he' hn'.le)) h₄.2 h₄.1)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (total_nn _ _ _ _ _) hn'.le),
    div_lt_iff₀ hn']
  refine hbound.trans_lt (mul_lt_mul_of_pos_right ?_ hn')
  have heq : (16*L+5)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [heq,hδ]

end Sum

section Polynomial

variable {N R K : ℕ → ℕ} {d e : ℕ} {β C : ℝ}

lemma light (hβ : 0 < β)
    (hn : ∀ᶠ n in atTop, N n + 1 ≤ (n+2)^d)
    (hr : ∀ᶠ n in atTop, R n + 1 ≤ (n+2)^e)
    (hk : ∀ᶠ n in atTop, (K n:ℝ) * block β n ≤ C*n) :
    Light N R K := by
  have h₁ := negligible (β := 1) one_pos hn
  simp only [Real.rpow_one] at h₁
  have h₂ := ((aggregate_cost hβ hn hk).const_mul (2:ℝ)).add
    ((aggregate_cost hβ hr hk).const_mul (3:ℝ))
  simp only [mul_zero,add_zero] at h₂
  intro δ hδ
  filter_upwards [h₁.eventually (gt_mem_nhds hδ),h₂.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n h h' hp
  have hp' : 0 < (n:ℝ) := by positivity
  refine ⟨((div_lt_iff₀ hp').mp h).le,?_⟩
  apply (div_le_iff₀ hp').mp
  refine le_trans (le_of_eq ?_) h'.le
  ring

end Polynomial

end Forecasts
end
