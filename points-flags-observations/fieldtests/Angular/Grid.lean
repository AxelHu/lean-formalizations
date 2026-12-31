import Angular.Observations

/-! # Charging the same absolute labels along each chain -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Run

variable {Ω V W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass W]
    [Countable V] [Countable W]
    {R : Ω → V} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- A chain chosen after seeing the sample. A later use of a particular
time must reuse the same absolute label. -/
structure Run (Ω V W : Type*) [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W] where
  lag : ℕ
  time : ℕ → ℕ
  start : ℕ → ℕ
  le : ∀ j, start j ≤ time j
  mesh : ℕ → Ω → V
  read : ℕ → Ω → W
  hm : ∀ j, Measurable (mesh j)
  hr : ∀ j, Measurable (read j)

namespace Run

variable (J : Run Ω V W)

def probe (j : ℕ) : Probe Ω V V W where
  start := J.start j
  stop := J.time j
  le := J.le j
  coarse := J.mesh j
  fine := J.mesh (j+J.lag)
  report := J.read j
  base_m := J.hm j
  fine_m := J.hm _
  label_m := J.hr j

def allowed {N : ℕ} (P : Fin N → Probe Ω V V W) (K : ℕ) :=
  ∀ j < K, ∃ i, J.probe j = P i

variable (b : ℕ → Measure Ω) (x : Ω)

def surprise (j : ℕ) := loss (b 0) (J.mesh j) x

def overhang (j : ℕ) := extra (b 0) (J.mesh (j+J.lag)) (J.mesh j) x

def advance (j : ℕ) := extra (b (J.time j)) (J.mesh j) (J.mesh (j+J.lag)) x

def predict (j : ℕ) :=
  extra (b (J.start j)) (pair (J.mesh j) (J.mesh (j+J.lag))) (J.read j) x

def adjustment (j : ℕ) :=
  movement (b (J.start j)) (b (J.time j)) (J.mesh j) (J.read j) x

def surplusCost (j : ℕ) :=
  max 0 (defect (b 0) (b (J.time j)) (J.mesh j) (J.mesh (j+J.lag)) x)

def charge (j : ℕ) := |J.adjustment b x j| + J.surplusCost b x j

def bill (S : ℕ → ℝ) (t : ℝ) (j : ℕ) := 2*J.overhang b x j +
  2*(S (j+J.lag)-S j-J.advance b x j) + J.predict b x j + 3*t

def Passed (t : ℝ) (j : ℕ) :=
  Screen (b 0) (b (J.start j)) (b (J.time j)) (J.mesh j) (J.mesh (j+J.lag)) (J.read j) t x

omit [MeasurableSingletonClass V] [Countable V] [MeasurableSingletonClass W] [Countable W]
  [StandardBorelSpace Ω] [Nonempty Ω] in
lemma prior (j : ℕ) :
    extra (b 0) (J.mesh j) (J.mesh (j+J.lag)) x =
      J.surprise b x (j+J.lag) - J.surprise b x j + J.overhang b x j := by
  unfold extra Run.surprise Run.overhang
  rw [flip_loss (b 0) (J.mesh j) (J.mesh (j+J.lag))]
  unfold extra
  ring

end Run

end Run

section Accounts

open Finset

variable {Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace W]

namespace Run

variable (J : Run Ω V W) (b : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (b n)]
    (x : Ω) {K : ℕ} {B t e : ℝ}

theorem line (S : ℕ → ℝ) (ht : 0 ≤ t) (j : ℕ) (h : J.Passed b x t j) :
    J.charge b x j ≤ 2*((J.surprise b x (j+J.lag)-S (j+J.lag)) -
      (J.surprise b x j-S j)) + J.bill b x S t j := by
  exact row_bound h ht (J.prior b x j).le
    (show S (j+J.lag)-S j-(S (j+J.lag)-S j-J.advance b x j) ≤ J.advance b x j by
      rw [sub_sub_cancel]) le_rfl

/-- Errors in the interior appear through their sum. The initial
discrepancies only have to be bounded below, the terminal ones above. -/
theorem account (S : ℕ → ℝ) (ht : 0 ≤ t)
    (hp : ∀ j < K, J.Passed b x t j)
    (h₀ : ∀ i < J.lag, -B ≤ J.surprise b x i - S i)
    (h₁ : ∀ i < J.lag, J.surprise b x (K+i) - S (K+i) ≤ B) :
    (∑ j ∈ range K, J.charge b x j) ≤ 4*J.lag*B + ∑ j ∈ range K, J.bill b x S t j :=
  ledger (D := fun i ↦ J.surprise b x i - S i) _ _ h₀ h₁ fun j hj ↦
    J.line b x S ht j (hp j hj)

theorem finite (S : ℕ → ℝ) (ht : 0 ≤ t)
    (hp : ∀ j < K, J.Passed b x t j)
    (h₀ : ∀ i < J.lag, -B ≤ J.surprise b x i - S i)
    (h₁ : ∀ i < J.lag, J.surprise b x (K+i) - S (K+i) ≤ B)
    (hu : ∀ j < K, J.overhang b x j ≤ e)
    (hl : ∀ j < K, S (j+J.lag)-S j-e ≤ J.advance b x j)
    (hw : ∀ j < K, J.predict b x j ≤ e) :
    (∑ j ∈ range K, J.charge b x j) ≤ 4*J.lag*B + K*(5*e+3*t) := by
  refine (J.account b x S ht hp h₀ h₁).trans (add_le_add_right ?_ _)
  have he (j : ℕ) (hj : j ∈ range K) : J.bill b x S t j ≤ 5*e+3*t := by
    have hi := mem_range.mp hj
    unfold bill
    linarith only [hu j hi,hl j hi,hw j hi]
  exact (sum_le_sum he).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

end Run

end Accounts

end Angular
end
