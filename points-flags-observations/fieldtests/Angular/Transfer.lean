import Angular.Conditioning

/-! # Two signed changes and one-sided endpoint control -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Single

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ σ : Measure Ω} {t : ℝ}
variable {τ : Measure Ω}

/-- Four comparisons suffice for each transfer. Y is the finer flag
record, R the coarse one, Z the label to be transferred. -/
structure Screen (ρ σ τ : Measure Ω) (R : Ω → V) (Y : Ω → U)
    (Z : Ω → W) (t : ℝ) (x : Ω) : Prop where
  full : More ρ τ R Y t x
  middle : More ρ σ R Y t x
  read : More σ τ R Z t x
  joint : More σ τ (pair R Z) Y t x

def defect (ρ τ : Measure Ω) (R : Ω → V) (Y : Ω → U) (x : Ω) :=
  extra ρ R Y x - extra τ R Y x

def movement (σ τ : Measure Ω) (R : Ω → V) (Z : Ω → W) (x : Ω) :=
  extra σ R Z x - extra τ R Z x

def toll (ρ σ τ : Measure Ω) (R : Ω → V) (Y : Ω → U) (Z : Ω → W) (x : Ω) :=
  |movement σ τ R Z x| + max 0 (defect ρ τ R Y x)

lemma seen.switch (h : seen ρ (pair (pair R Z) Y) x) :
    seen ρ (pair (pair R Y) Z) x := by
  simpa only [seen,cell,pair,Prod.mk.injEq,and_assoc,and_left_comm,and_comm] using h

variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]

omit [IsFiniteMeasure σ] in
theorem Screen.bounds (h : Screen ρ σ τ R Y Z t x) :
    -t ≤ defect ρ τ R Y x ∧ -t ≤ movement σ τ R Z x ∧
    movement σ τ R Z x ≤ defect ρ τ R Y x + extra σ (pair R Y) Z x + 2*t := by
  unfold defect movement
  refine ⟨by linarith only [h.full.compare],by linarith only [h.read.compare],?_⟩
  linarith only [chain σ R Y Z x,chain τ R Y Z x,h.middle.compare,h.joint.compare,
    nonnegative h.joint.new.switch]

/-- Keeping the signed defect through the absolute value saves one full
likelihood loss per start in the accumulated bound. -/
theorem Screen.toll (ht : 0 ≤ t) (h : Screen ρ σ τ R Y Z t x) :
    Angular.toll ρ σ τ R Y Z x ≤
      2 * defect ρ τ R Y x + extra σ (pair R Y) Z x + 3*t := by
  obtain ⟨hd,hm,hu⟩ := h.bounds
  have ha : |movement σ τ R Z x| ≤ defect ρ τ R Y x + extra σ (pair R Y) Z x + 2*t := by
    exact abs_le.mpr ⟨by linarith only [hm,hd,nonnegative h.joint.old.switch],hu⟩
  have hp : max 0 (defect ρ τ R Y x) ≤ defect ρ τ R Y x + t := by
    refine max_le (by linarith) ?_
    linarith only [ht]
  unfold Angular.toll
  linarith only [ha,hp]

end Single

section Ends

open Finset

variable {K L : ℕ} {D : ℕ → ℝ} {B : ℝ}

/-- Only the first and last L values survive, even when the two
boundary strips overlap. -/
theorem cancel (D : ℕ → ℝ) (K L : ℕ) :
    (∑ i ∈ range K, (D (i+L) - D i)) =
      ∑ i ∈ range L, (D (K+i) - D i) := by
  have h := sum_range_add D L K
  rw [add_comm L K,sum_range_add D K L] at h
  simp_rw [add_comm L] at h
  rw [sum_sub_distrib,sum_sub_distrib]
  linarith

theorem sides (h₀ : ∀ i < L, -B ≤ D i) (h₁ : ∀ i < L, D (K+i) ≤ B) :
    (∑ i ∈ range K, (D (i+L)-D i)) ≤ 2*L*B := by
  rw [cancel]
  calc
    _ ≤ ∑ _ ∈ range L, (2*B) := sum_le_sum fun i hi ↦ by
      linarith only [h₀ i (mem_range.mp hi),h₁ i (mem_range.mp hi)]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- There is no penalty from an interior value of D, even an unbounded one.
The row errors need only have a small total sum. -/
theorem ledger (T E : ℕ → ℝ) (h₀ : ∀ i < L, -B ≤ D i)
    (h₁ : ∀ i < L, D (K+i) ≤ B)
    (h : ∀ i < K, T i ≤ 2*(D (i+L)-D i)+E i) :
    (∑ i ∈ range K, T i) ≤ 4*L*B + ∑ i ∈ range K, E i := by
  refine le_trans (sum_le_sum fun i hi ↦ h i (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← Finset.mul_sum]
  linarith only [sides h₀ h₁]

end Ends

section Direct

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ σ : Measure Ω} {t : ℝ}
variable {τ : Measure Ω}
variable [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    {H H' S S' e₁ e₂ e₃ : ℝ}

/-- The three error terms can be accounted for with signs. -/
theorem row_bound (h : Screen ρ σ τ R Y Z t x) (ht : 0 ≤ t)
    (hf : extra ρ R Y x ≤ H'-H+e₁)
    (hl : S'-S-e₂ ≤ extra τ R Y x)
    (hw : extra σ (pair R Y) Z x ≤ e₃) :
    toll ρ σ τ R Y Z x ≤ 2*((H'-S')-(H-S))+(2*e₁ + 2*e₂ + e₃ + 3*t) := by
  refine (h.toll ht).trans ?_
  unfold defect
  linarith only [hf,hl,hw]

end Direct

end Angular
end
