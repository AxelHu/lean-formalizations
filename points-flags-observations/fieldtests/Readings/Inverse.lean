import Readings.Paths
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Sharp identification thresholds with actual measurements -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Readings
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe
open scoped Matrix.Norms.Operator

section Trials

/-- A single experimental system. The mark space may be a singleton. -/
structure Trial (d : ℕ) (Ω M : Type*) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  mark : Ω → M
  state : Ω → Col d → ℝ

variable {d k l : ℕ} {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq M]
    {U D : Set (Col d → ℝ)} {s : Spectrum d} {z : Allowance}
    {T W : Trial d Ω M} {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}
    {ε : ℝ}

def Trial.answers (T : Trial d Ω M) (U : Set (Col d → ℝ))
    (H : Mat d → Fin k → ℝ) (a : ℝ) := Returned T.law T.mark T.state U H a

structure Estimates (T : Trial d Ω M) (U : Set (Col d → ℝ)) (s : Spectrum d)
    (z : Allowance) (H : Mat d → Fin k → ℝ) : Prop where
  state : Measurable T.state
  labels : Measurable T.mark
  positive : (T.law : Measure Ω).map T.state U ≠ 0
  null : AnalyticNull ((T.law : Measure Ω).map T.state) U
  scores : ∃ c : ℝ, 0 < c ∧ ∃ P : ℕ → Patch (T.state ⁻¹' U),
    ∀ᵐ x ∂(T.law : Measure Ω), T.state x ∈ U →
      Fits (source T.law T.mark (T.mark x)) T.state H P s z c x

theorem Estimates.answers (h : Estimates T U s z F)
    (hu : Domain U) (hf : onChart F U) (a : ℝ) :
    T.answers U F a ↔ a = reading F U s z := by
  obtain ⟨c,hc,P,hP⟩ := h.scores
  exact observed_iff h.labels h.state h.null hu.isOpen.measurableSet hf h.positive hc P hP a

def sameAnswer (T W : Trial d Ω M) (U D : Set (Col d → ℝ))
    (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ) (ε : ℝ) : Prop :=
  ∃ y a b, T.answers U F a ∧ W.answers D G b ∧ |y-a| ≤ ε ∧ |y-b| ≤ ε

theorem compare_answers (hu : Domain U) (hd : Domain D)
    (hf : onChart F U) (hg : onChart G D)
    (h₁ : Estimates T U s z F) (h₂ : Estimates W D s z G) :
    sameAnswer T W U D F G ε ↔ agrees F U G D s z ε := by
  constructor
  · rintro ⟨y,a,b,ha,hb,h₃,h₄⟩
    rw [h₁.answers hu hf] at ha
    rw [h₂.answers hd hg] at hb
    exact ⟨y,ha ▸ h₃,hb ▸ h₄⟩
  · rintro ⟨y,h₃,h₄⟩
    exact ⟨y,_,_,(h₁.answers hu hf _).mpr rfl,(h₂.answers hd hg _).mpr rfl,h₃,h₄⟩

end Trials

section Thresholds

variable {d k l : ℕ} {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableEq M]
    {U D : Set (Col d → ℝ)} {s : Spectrum d} {z : Allowance}
    {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ}
    {ε : ℝ}

variable {T W : Spectrum d → Allowance → Trial d Ω M}

def Tested (T : Spectrum d → Allowance → Trial d Ω M)
    (U : Set (Col d → ℝ)) : Prop :=
  ∀ (s : Spectrum d) (z : Allowance), bills s z →
    ∀ {k : ℕ} (F : Mat d → Fin k → ℝ), onChart F U → Estimates (T s z) U s z F

def Measured (T W : Spectrum d → Allowance → Trial d Ω M)
    (U D : Set (Col d → ℝ)) (E : Finset (Col d)) (ε : ℝ) : Prop :=
  ∀ {k l : ℕ} (F : Mat d → Fin k → ℝ) (G : Mat d → Fin l → ℝ),
    onChart F U → onChart G D →
    (∀ s z, bills s z → sameAnswer (T s z) (W s z) U D F G ε) →
    localRank F U E = localRank G D E

theorem measured_iff (hu : Domain U) (hd : Domain D) (ht : Tested T U) (hw : Tested W D)
    (E : Finset (Col d)) : Measured T W U D E ε ↔ Decodes U D univ bills E ε := by
  constructor
  · intro hm k l F G hf hg h
    exact hm F G hf hg fun s z hz ↦
      (compare_answers hu hd hf hg (ht s z hz F hf) (hw s z hz G hg)).mpr
        (h s (mem_univ _) z hz)
  · intro hm k l F G hf hg h
    exact hm F G hf hg fun s _ z hz ↦
      (compare_answers hu hd hf hg (ht s z hz F hf) (hw s z hz G hg)).mp (h s z hz)

/-- Only the local probability input is assumed for each requested
trial. The numerical answer and its sharp threshold are conclusions. -/
theorem measured_threshold (hu : Domain U) (hd : Domain D) (ht : Tested T U) (hw : Tested W D)
    (hn : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E, Accessible E → Measured T W U D E ε) ↔ ε < gap d / 2 := by
  simp_rw [measured_iff hu hd ht hw]
  exact Ranks.threshold hu hd hn he

theorem measured_flags (hu : Domain U) (hd : Domain D) (ht : Tested T U) (hw : Tested W D)
    (hn : 2 ≤ d) (he : 0 ≤ ε) :
    (∀ E, OnlyFlags E → Measured T W U D E ε) ↔ ε < flagGap d / 2 := by
  simp_rw [measured_iff hu hd ht hw]
  exact Ranks.flag_threshold hu hd hn he

/-- Below the threshold the witnesses need local probability tests
only on the finite query list and only for the two observations at hand. -/
theorem measured_menu (hn : 2 ≤ d) (he : 0 ≤ ε) (hb : ε < gap d / 2) :
    ∃ C : Finset (Col d) → Spectrum d, ∀ {k l : ℕ}
      {U D : Set (Col d → ℝ)} {F : Mat d → Fin k → ℝ} {G : Mat d → Fin l → ℝ},
      Domain U → Domain D → onChart F U → onChart G D →
      (∀ E, Accessible E → E.Nonempty → ∀ S ⊆ E, S.Nonempty →
        ∃ T W : Trial d Ω M, Estimates T U (C E) ((C E).cost.total S) F ∧
          Estimates W D (C E) ((C E).cost.total S) G ∧ sameAnswer T W U D F G ε) →
      ∀ E, Accessible E → localRank F U E = localRank G D E := by
  obtain ⟨C,hC⟩ := Ranks.finite_menu hn he hb
  refine ⟨C,?_⟩
  intro k l U D F G hu hd hf hg h
  apply hC hu hd hf hg
  intro E hE hn S hs hs'
  obtain ⟨T,W,ht,hw,ha⟩ := h E hE hn S hs hs'
  exact (compare_answers hu hd hf hg ht hw).mp ha

end Thresholds

end Readings
end
