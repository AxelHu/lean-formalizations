import Strict.AtomTest

/-! The one-letter test of §8.2 at a single fixed accuracy.
Only the centre and the dyadic subannulus of the rejection band are used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology InformationTheory
open scoped ENNReal ProbabilityTheory

namespace ExactA.Strict

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
  [TopologicalSpace X] [SecondCountableTopology X]

/-- Unlike a metric, the relative displacement need not be symmetric.
Continuity is needed only at the centre, relative to the chosen lifts. -/
structure AnnularTest (κ : Kernel A Y) (chart : A → X) (s : Set A) where
  displacement : A → A → ℝ
  positive : ∀ a ∈ s, ∀ b ∈ s, b ≠ a → 0 < displacement a b
  small : ∀ a ∈ s, ∀ ε : ℝ, 0 < ε →
    ∃ U : Set X, IsOpen U ∧ chart a ∈ U ∧ ∀ b ∈ s, chart b ∈ U → displacement a b ≤ ε
  test : ∀ a ∈ s, ∃ (lo hi : ℝ) (j₀ : ℕ), lo < hi ∧
    ∀ j ≥ j₀, ∃ E : Set Y, hi ≤ (κ a).real E ∧
      ∀ b ∈ s, (1/2 : ℝ)^(j+1) < displacement a b →
        displacement a b ≤ (1/2 : ℝ)^j → (κ b).real E ≤ lo

variable {κ : Kernel A Y} {chart : A → X} {s : Set A}

omit [SecondCountableTopology X] in
theorem AnnularTest.separates (h : AnnularTest κ chart s) :
    ∀ a ∈ s, Separates κ chart s a := by
  intro a ha
  obtain ⟨lo, hi, j₀, gap, ht⟩ := h.test a ha
  have hp : (0 : ℝ) < 1/2 := by linarith
  have hu : (1/2 : ℝ) < 1 := by linarith
  obtain ⟨U, ho, hm, hU⟩ := h.small a ha _ (pow_pos hp j₀)
  refine ⟨U, hi - lo, ho, hm, sub_pos.mpr gap, ?_⟩
  intro b hb hmem hne
  have hsmall := hU b hb hmem
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one (h.positive a ha b hb hne)
    (hsmall.trans (pow_le_one₀ hp.le hu.le)) hp hu
  have hj : j₀ ≤ j := by
    by_contra! hlt
    exact h₁.not_ge (hsmall.trans (pow_le_pow_of_le_one hp.le hu.le hlt))
  obtain ⟨E, hE, he⟩ := ht j hj
  exact ⟨E, sub_le_sub hE (he b hb h₁ h₂)⟩

/-- A finite KL budget against one reference law forces pure atomicity
of the label law. In the paper the reference is the observation marginal. -/
theorem atoms_of_annuli [MeasurableSpace.CountablyGenerated Y]
    {p : Measure A} [IsProbabilityMeasure p] [IsMarkovKernel κ]
    (ν : Measure Y) [IsFiniteMeasure ν]
    (hi : klDiv (p ⊗ₘ κ) (p.prod ν) ≠ ∞)
    (hs : ∀ᵐ a ∂p, a ∈ s) (ht : AnnularTest κ chart s) :
    ∃ t : Set A, t.Countable ∧ ∀ᵐ a ∂p, a ∈ t :=
  countable_support chart ν (klDiv_ne_top_iff.mp hi).1 hs ht.separates

end ExactA.Strict
