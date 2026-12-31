import Forecasts.Windows
import Forecasts.Choices

/-! # A finite bound with a separate error for every start -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Forecasts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular

section Local

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {z : Ω → Z} {Q : Ω → U}
variable [MetricSpace Z] [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace A] [Nonempty A]
    {l n : ℕ} {P : Fin l → Panel Ω Y A Z U}
    {C t B e : ℝ} {f : Ω → ℝ} {x : Ω}
variable {W : Type*} [MeasurableSpace W] {J : Run Ω U W}
    {d w ε h : ℝ} {K j : ℕ} {err : ℕ → ℝ}

/-- An arbitrary error allocation along the chain. Only the ends have
a clock constraint and only the right ends use readability. -/
structure Grid (P : Fin l → Panel Ω Y A Z U) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω) (x : Ω) (J : Run Ω U W)
    (K n : ℕ) (d B : ℝ) (err : ℕ → ℝ) : Prop where
  initial : ∀ j < J.lag, Traces P v z a T x 0 (J.time j) (J.mesh j) B
  terminal : ∀ j < J.lag,
    Available P μ v z a T 0 (J.time (K+j)) (J.mesh (K+j)) ∧
    (J.time (K+j) : ℝ) ≤ d*n ∧
    surprise μ v a T x (J.mesh (K+j)) (J.time (K+j)) ≤ B
  rows : ∀ j < K, Traces P v z a T x (J.time j) (J.time (j+J.lag))
    (J.mesh (j+J.lag)) (err j)

def rowCost (J : Run Ω U W) (b : ℕ → Measure Ω) (x : Ω) (j : ℕ) :=
  2*J.overhang b x j + 2*loss (b (J.time j)) (J.mesh j) x + J.predict b x j

lemma Grid.last (hg : Grid P μ v z a T x J K n d B err)
    (hs : Trends (fun i ↦ Orbit.score T (reading μ v z a) i x)
      (fun i ↦ Orbit.score T f i x) w d ε n)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) (hj : j < J.lag) :
    J.surprise (beliefs μ v (tape T a) x) x (K+j) - Orbit.score T f (J.time (K+j)) x ≤
      B + 2*ε*n+t := by
  obtain ⟨ha,ht,hb⟩ := hg.terminal j hj
  have h₀ : Orbit.score T (reading μ v z a) 0 x = 0 := by simp [Orbit.score]
  change surprise μ v a T x _ 0 - _ ≤ _
  linarith only [ha.upper hp,hs.upper _ ht,hs.lower _ ht,hb,h₀]

lemma Grid.row (hg : Grid P μ v z a T x J K n d B err)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) (hC : 0 ≤ C)
    (hj : j < K) (hr : J.Passed (beliefs μ v (tape T a) x) x h j) :
    let b := beliefs μ v (tape T a) x
    J.bill b x (fun i ↦ Orbit.score T f (J.time i) x) h j ≤
      rowCost J b x j + 2*C*err j + 2*t + 3*h := by
  dsimp only
  have h₁ := (hg.rows j hj).lower hC hp
  have h₂ := fine_lower hr (J.time (j+J.lag))
  unfold Run.bill rowCost
  unfold surprise at h₁
  unfold beliefs at *
  linarith only [h₁,h₂]

end Local

section Moving

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {z : Ω → Z} {Q : Ω → U}
variable [MetricSpace Z] [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    [StandardBorelSpace A] [Nonempty A]
    {l n : ℕ} {P : Fin l → Panel Ω Y A Z U}
    {C t B e : ℝ} {f : Ω → ℝ} {x : Ω}
variable {W : Type*} [MeasurableSpace W] {J : Run Ω U W}
    {d w ε h : ℝ} {K j : ℕ} {err : ℕ → ℝ}

open Finset

/-- Sum first, then take a limit. A single row can lose a full block. -/
theorem Grid.sum (hg : Grid P μ v z a T x J K n d B err)
    (hs : Trends (fun i ↦ Orbit.score T (reading μ v z a) i x)
      (fun i ↦ Orbit.score T f i x) w d ε n)
    (hp : ∀ j, (P j).valid μ v z a T f C t x) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hr : ∀ j < K, J.Passed (beliefs μ v (tape T a) x) x h j) :
    let b := beliefs μ v (tape T a) x
    (∑ j ∈ range K, J.charge b x j) ≤
      4*J.lag*((1+C)*B+2*ε*n+t) + (∑ j ∈ range K, rowCost J b x j) +
      2*C*(∑ j ∈ range K, err j) + K*(2*t+3*h) := by
  let b := beliefs μ v (tape T a) x
  let S (j) := Orbit.score T f (J.time j) x
  have hi (j) (hj : j < J.lag) :
      -((1+C)*B+2*ε*n+t) ≤ J.surprise b x j - S j := by
    refine le_trans ?_ ((hg.initial j hj).start hC hp)
    linarith only [hB,mul_nonneg he (Nat.cast_nonneg (α := ℝ) n)]
  have he' (j) (hj : j < J.lag) :
      J.surprise b x (K+j) - S (K+j) ≤ (1+C)*B+2*ε*n+t := by
    exact (hg.last hs hp hj).trans (by linarith only [mul_nonneg hC hB])
  have hs' := sum_le_sum (s := range K) fun j hj ↦
    hg.row hp hC (mem_range.mp hj) (hr _ (mem_range.mp hj))
  refine le_trans (J.account b x S hh hr hi he') ((add_le_add le_rfl hs').trans_eq ?_)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  ring

end Moving

end Forecasts
end
