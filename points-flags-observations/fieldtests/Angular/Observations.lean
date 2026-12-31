import Angular.Transfer

/-! # Conditional experiments on a sampled finite prefix -/

noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory InformationTheory Metric
open scoped Topology ENNReal NNReal ProbabilityTheory Classical
namespace Angular
open LocalTest.Masked LocalTest.Masked.Jets LocalTest.Masked.Ranks
open SharpProbe Readings
open scoped Matrix.Norms.Operator

section Records

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

def before (tag : Ω → M) (tape : Ω → ℕ → A) (i : ℕ) (x : Ω) : M × (Fin i → A) :=
  (tag x,fun n ↦ tape x n)

def shorten (h : i ≤ j) (x : M × (Fin j → A)) : M × (Fin i → A) :=
  (x.1,fun n ↦ x.2 (Fin.castLE h n))

lemma before_m (ht : Measurable tag) (ha : Measurable tape) (i : ℕ) :
    Measurable (before tag tape i) :=
  ht.prodMk (measurable_pi_lambda _ fun n ↦ (measurable_pi_apply n.val).comp ha)

lemma shorten_m (h : i ≤ j) :
    Measurable (shorten (M := M) (A := A) h) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun n ↦
    (measurable_pi_apply (Fin.castLE h n)).comp measurable_snd)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def belief (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → M)
    (tape : Ω → ℕ → A) (i : ℕ) := post μ (before tag tape i)

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (tag : Ω → M)
    (tape : Ω → ℕ → A) (i : ℕ) (x : Ω) :
    IsProbabilityMeasure (belief μ tag tape i x) := by unfold belief; infer_instance

theorem compare_prefix (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ht : Measurable tag) (ha : Measurable tape) (h : i ≤ j)
    (hr : Measurable R) (hy : Measurable Y) (t : ℝ) :
    μ {x | ¬More (belief μ tag tape i x) (belief μ tag tape j x) R Y t x} ≤
      ENNReal.ofReal (exp (-t)) :=
  nested μ (before_m ht ha j) (shorten_m h) (g := before tag tape i) rfl hr hy t

end Records

section TrialBound

variable {Ω V U W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass V] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    [Countable V] [Countable U] [Countable W]
    {R : Ω → V} {Y : Ω → U} {Z : Ω → W} {x : Ω} {ρ : Measure Ω}

variable {A M : Type*} [MeasurableSpace A] [MeasurableSpace M]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {i j : ℕ}
    {tag : Ω → M} {tape : Ω → ℕ → A}

structure Probe (Ω V U W : Type*) [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSpace U] [MeasurableSpace W] where
  start : ℕ
  stop : ℕ
  le : start ≤ stop
  coarse : Ω → V
  fine : Ω → U
  report : Ω → W
  base_m : Measurable coarse
  fine_m : Measurable fine
  label_m : Measurable report

variable [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

def Probe.ok (tag : Ω → M) (tape : Ω → ℕ → A) (t : ℝ)
    (P : Probe Ω V U W) (x : Ω) :=
  Screen (belief μ tag tape 0 x) (belief μ tag tape P.start x)
    (belief μ tag tape P.stop x) P.coarse P.fine P.report t x

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure μ] in
lemma four {A B C D : Ω → Prop} {a : ℝ≥0∞}
    (h₁ : μ {x | ¬A x} ≤ a) (h₂ : μ {x | ¬B x} ≤ a)
    (h₃ : μ {x | ¬C x} ≤ a) (h₄ : μ {x | ¬D x} ≤ a)
    {P : Ω → Prop} (h : ∀ x, A x → B x → C x → D x → P x) :
    μ {x | ¬P x} ≤ 4*a := by
  have hs : {x | ¬P x} ⊆ ({x | ¬A x} ∪ {x | ¬B x}) ∪ ({x | ¬C x} ∪ {x | ¬D x}) := by
    intro x hx
    simp only [mem_union,mem_setOf_eq]
    by_contra! hj
    exact hx (h x hj.1.1 hj.1.2 hj.2.1 hj.2.2)
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  refine le_trans (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂))
    ((measure_union_le _ _).trans (add_le_add h₃ h₄))) ?_
  exact le_of_eq (by ring)

theorem Probe.budget (ht : Measurable tag) (ha : Measurable tape)
    (P : Probe Ω V U W) (t : ℝ) :
    μ {x | ¬P.ok μ tag tape t x} ≤ 4 * ENNReal.ofReal (exp (-t)) :=
  four μ (compare_prefix μ ht ha (Nat.zero_le P.stop) P.base_m P.fine_m t)
    (compare_prefix μ ht ha (Nat.zero_le P.start) P.base_m P.fine_m t)
    (compare_prefix μ ht ha P.le P.base_m P.label_m t)
    (compare_prefix μ ht ha P.le (pair_m P.base_m P.label_m) P.fine_m t)
    (fun _ h₁ h₂ h₃ h₄ ↦ ⟨h₁,h₂,h₃,h₄⟩)

end TrialBound

end Angular
end
