import Triangles.Product
import Signal.Frame

/-! # The adjacent signal from a single letter -/

noncomputable section
open Filter Real MeasureTheory ProbabilityTheory Set InformationTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace Triangles
open FlagRecovery.Barrier.Address FlagRecovery.Decoder
universe u
open LocalTest.Masked LocalTest.Masked.FirstCut
open FlagRecovery.PositionTail FlagRecovery.PositionTail.Mask FlagRecovery.Decoder.PairCost
open LocalTest.Masked.Directions
open LocalTest.Masked.Atlas LocalTest.Masked.CutRecovery LocalTest.Masked.Typical

section TrueProduct

open Fibres Matrix

variable {A : Type u} [MeasurableSpace A] {Ξ : Type*} [MeasurableSpace Ξ]
    {R : Ξ × A → Ξ} {d n : ℕ} {L : Form d (Ξ × A)}
    {X : Ξ × (ℕ → A) → Frame d} {Z : Ξ × (ℕ → A) → Block d}

/-- A single application of the action, on the sample where it holds. -/
structure StepAt (L : Form d (Ξ × A)) (R : Ξ × A → Ξ)
    (X : Ξ × (ℕ → A) → Frame d) (Z : Ξ × (ℕ → A) → Block d)
    (x : Ξ × (ℕ → A)) : Prop where
  first : CutRecovery.Lower (X x)
  link : Join (X x) (L.K (now x)) (X (walk R x)) (L.s (now x))
  point : Z x = L.evaluate (now x) (Z (walk R x))

def cost (L : Form d (Ξ × A)) (i : Fin d) (x : Ξ × (ℕ → A)) :=
  log |L.s (now x) i|

lemma cost_m (L : Form d (Ξ × A)) (i : Fin d) : Measurable (cost L i) :=
  (continuous_abs.measurable.comp ((L.lengths i).comp now_m)).log

structure Exact (L : Form d (Ξ × A)) (hR : Measurable R)
    (X : Ξ × (ℕ → A) → Frame d) (Z : Ξ × (ℕ → A) → Block d)
    (n : ℕ) (x : Ξ × (ℕ → A)) : Prop where
  link : Join (X x) ((product L hR n).K (atSample n x))
    (X ((walk R)^[n] x)) ((product L hR n).s (atSample n x))
  point : Z x = (product L hR n).evaluate (atSample n x) (Z ((walk R)^[n] x))
  diagonal : ∀ i, log |(product L hR n).s (atSample n x) i| =
    Likelihood.score (walk R) (cost L i) n x

lemma empty_exact (hR : Measurable R) {x : Ξ × (ℕ → A)} (hx : StepAt L R X Z x) :
    Exact L hR X Z 0 x := by
  constructor
  · refine ⟨lower_one,hx.first,fun i ↦ one_ne_zero,?_⟩
    change (X x).val * diagonal (1 : Block d) =
      (1 : Atlas.Square (Fin d)) * diagonal (1 : Block d) * (X x).val
    simp
  · change Z x = 0 + (1 * diagonal (1 : Block d)) *ᵥ Z x
    simp
  · intro i
    change log |(1 : ℝ)| = _
    simp [Likelihood.score]

lemma next_exact (hR : Measurable R) {x : Ξ × (ℕ → A)} (hx : StepAt L R X Z x)
    (ht : Exact L hR X Z n (walk R x)) : Exact L hR X Z (n+1) x := by
  let D := L.pull (leadingPair_m n)
  let E := (product L hR n).pull (nextPair_m hR n)
  let w := atSample (n+1) x
  have h₁ : Join (X x) (D.K w) (X (walk R x)) (D.s w) := hx.link
  have h₂ : Join (X (walk R x)) (E.K w) (X ((walk R)^[n] (walk R x))) (E.s w) := ht.link
  constructor
  · rw [Function.iterate_succ_apply]
    exact linked h₁ h₂
  · rw [Function.iterate_succ_apply]
    change Z x = (D.addTail E).evaluate w _
    rw [D.act E w h₁.nz,← show Z (walk R x) = E.evaluate w _ from ht.point]
    exact hx.point
  · intro i
    change log |D.s w i * E.s w i| = _
    rw [abs_mul,Real.log_mul (abs_ne_zero.mpr (h₁.nz i)) (abs_ne_zero.mpr (h₂.nz i)),
      Likelihood.score_succ]
    exact congrArg (fun a ↦ log |D.s w i| + a) (ht.diagonal i)

theorem all_words (hR : Measurable R) {x : Ξ × (ℕ → A)}
    (h : ∀ i : ℕ, StepAt L R X Z ((walk R)^[i] x)) (n : ℕ) :
    Exact L hR X Z n x := by
  induction n generalizing x with
  | zero => exact empty_exact hR (h 0)
  | succ n ih =>
    apply next_exact hR (h 0)
    apply ih
    intro i
    rw [← Function.iterate_succ_apply]
    exact h _

end TrueProduct

section SameLetter

open Fibres

variable {A : Type u} [MeasurableSpace A] {Ξ : Type*} [MeasurableSpace Ξ]
    {R : Ξ × A → Ξ} {d : ℕ} {L : Form d (Ξ × A)}
    {X : Ξ × (ℕ → A) → Frame d} {Z : Ξ × (ℕ → A) → Block d}
    {μ : Measure (Ξ × (ℕ → A))}

lemma StepAt.diag {x : Ξ × (ℕ → A)} (h : StepAt L R X Z x) (i : Fin d) :
    L.linear (now x) i i = L.s (now x) i := by
  rw [Form.linear,Matrix.mul_diagonal,h.link.word.unit,one_mul]

/-- The same letter form provides the scalar signal for any auxiliary
observation that keeps the reference. -/
def triangular {B : Type*} [MeasurableSpace B] (f : Ξ × (ℕ → A) → B)
    (h : ∀ᵐ x ∂μ, StepAt L R X Z x)
    (hi : ∀ i, Integrable (cost L i) μ) :
    Signal.Triangular μ (key f) (walk R) letter X where
  matrix z := L.linear (z.1.1,z.2)
  entries i j := (L.linear_m i j).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  lower := by
    filter_upwards [h] with x hx
    intro i j hij
    change L.linear (now x) i j = 0
    rw [Form.linear,Matrix.mul_diagonal,hx.link.word.left _ _ hij,zero_mul]
  regular := by
    filter_upwards [h] with x hx
    intro i
    change L.linear (now x) i i ≠ 0
    rw [hx.diag]
    exact hx.link.nz i
  finite := by
    intro i
    refine (hi i).congr ?_
    filter_upwards [h] with x hx
    change log |L.s (now x) i| = log |L.linear (now x) i i|
    rw [hx.diag]
  update := by
    filter_upwards [h] with x hx
    change L.linear (now x) * (X (walk R x)).val =
      (X x).val * Matrix.diagonal (fun i ↦ L.linear (now x) i i)
    simp only [hx.diag]
    exact hx.link.product.symm

end SameLetter

end Triangles
end
