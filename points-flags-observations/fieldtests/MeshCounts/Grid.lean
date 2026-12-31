import MeshCounts.Inventory

/-! # Three local counts and a terminal count -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace MeshCounts
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked.FirstCut (mass mass_mul)
open Angular
open Forecasts

section Row

variable {Ω A Y U W : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace W]
    {v : Ω → Y} {u' : Ω → ℕ → A} {r j : ℕ}
    {I : Fin r → Item.{u, _, _, _} v u'} {J : Run Ω U W} {x : Ω} {c t : ℝ}
    {b : ℕ → Measure Ω}

def Row (I : Fin r → Item.{u, _, _, _} v u') (J : Run Ω U W) (x : Ω) (j : ℕ) (c : ℝ) :=
  ∃ p q s : ℝ,
    Matched I x (fun b x ↦ J.overhang b x j) p ∧
    Matched I x (fun b x ↦ loss (b (J.time j)) (J.mesh j) x) q ∧
    Matched I x (fun b x ↦ J.predict b x j) s ∧ 2*p+2*q+s ≤ c

theorem Row.le (h : Row I J x j c) (hp : Paid I x b t) :
    rowCost J b x j ≤ c + 5*t := by
  obtain ⟨p,q,s,hh,hl,hs,hc⟩ := h
  unfold rowCost
  linarith only [hc,hh.le hp,hl.le hp,hs.le hp]

open Finset

theorem charge {K : ℕ} {g : ℕ → ℝ}
    (h : ∀ j < K, Row I J x j (g j)) (hp : Paid I x b t) :
    (∑ j ∈ range K, rowCost J b x j) ≤ (∑ j ∈ range K, g j) + 5*K*t := by
  refine (sum_le_sum (s := range K) (fun j hj ↦ (h j (mem_range.mp hj)).le hp)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

end Row

section Lists

variable {Ω A Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure Ω} {v : Ω → Y} {a : Ω → A} {T : Ω → Ω}
    {i k : ℕ}
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {z : Ω → Z} {Q : Ω → U}
variable [MetricSpace Z] [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ]
    {l n : ℕ} {P : Fin l → Panel Ω Y A Z U}
    {C t B e : ℝ} {f : Ω → ℝ} {x : Ω}
variable {W : Type*} [MeasurableSpace W] {J : Run Ω U W}
    {d w ε h : ℝ} {K j : ℕ} {err : ℕ → ℝ}

variable {r : ℕ} {I : Fin r → Item.{u, _, _, _} v (tape T a)} {c : ℕ → ℝ}

open Finset

structure Listed (P : Fin l → Panel Ω Y A Z U) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → Y) (z : Ω → Z) (a : Ω → A) (T : Ω → Ω)
    (I : Fin r → Item.{u, _, _, _} v (tape T a)) (x : Ω) (J : Run Ω U W)
    (K n : ℕ) (d B : ℝ) (err c : ℕ → ℝ) : Prop where
  initial : ∀ j < J.lag, Traces P v z a T x 0 (J.time j) (J.mesh j) B
  terminal : ∀ j < J.lag,
    Available P μ v z a T 0 (J.time (K+j)) (J.mesh (K+j)) ∧
    (J.time (K+j) : ℝ) ≤ d*n ∧
    Matched I x (fun b w ↦ loss (b (J.time (K+j))) (J.mesh (K+j)) w) B
  rows : ∀ j < K, Traces P v z a T x (J.time j) (J.time (j+J.lag))
    (J.mesh (j+J.lag)) (err j) ∧ Row I J x j (c j)

theorem Listed.grid (h : Listed P μ v z a T I x J K n d B err c)
    (hp : Paid I x (beliefs μ v (tape T a) x) t) (ht : 0 ≤ t) :
    Grid P μ v z a T x J K n d (B+t) err ∧
    (∑ j ∈ range K, rowCost J (beliefs μ v (tape T a) x) x j) ≤
      (∑ j ∈ range K, c j) + 5*K*t := by
  refine ⟨⟨?_,?_,fun j hj ↦ (h.rows j hj).1⟩,charge (fun j hj ↦ (h.rows j hj).2) hp⟩
  · intro j hj
    obtain ⟨i,hi,he,hl,hm⟩ := h.initial j hj
    exact ⟨i,hi,he,hl,hm.trans (le_add_of_nonneg_right ht)⟩
  · intro j hj
    obtain ⟨ha,ht,hb⟩ := h.terminal j hj
    exact ⟨ha,ht,hb.le hp⟩

end Lists

end MeshCounts
end
