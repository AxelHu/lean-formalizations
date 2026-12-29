import SharpValid
import SharpAngle

/-!
## Single-matrix literature inputs, explicitly separated

No external statement here has a conclusion involving a flag, a joint
martingale, a return time, the radius, a sharp extremum, or a reversal
identity. Each field below is a proposition, never an axiom.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Tape

universe u

variable {D U : Type*} [MeasurableSpace D]

/-- Invertible support elements, in the relative topology on GL. -/
def supportUnits {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace (X →L[ℝ] X)] (ν : Measure D) (A : D → X →L[ℝ] X) :=
  {B : X →L[ℝ] X | B ∈ (ν.map A).support ∧ Function.Injective B}

/-- Strong irreducibility and proximality, the latter expressed as a
nonzero rank-one limit of real rescalings of products of support elements. -/
def SIP {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace (X →L[ℝ] X)] (ν : Measure D) (A : D → X →L[ℝ] X) :=
  Strong (fun B : supportUnits ν A => B.val) ∧
    ∃ B : X →L[ℝ] X, Module.finrank ℝ (LinearMap.range B.toLinearMap) = 1 ∧
      B ∈ closure {F | ∃ (c : ℝ) (L : X →L[ℝ] X),
        L ∈ Submonoid.closure (supportUnits ν A) ∧ F = c • L}

/-- Benoist–Quint, Lemma 4.13, restricted to a strongly irreducible
semigroup in the support. An exterior subquotient acts continuously,
has logarithmic loss bounded on products, and has at most the exterior
power's growth for the matrix and its inverse up to a change of norm. -/
def BQ13 (ν : Measure D) [IsProbabilityMeasure ν] (read : D → U) :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    (T : U → V →L[ℝ] V), Measurable (T ∘ read) →
    (∀ u, Function.Injective (T u)) →
    ∀ S : Set (V →L[ℝ] V), Strong (fun B : S => B.val) →
    S ⊆ supportUnits ν (T ∘ read) → (∀ u, T u ∈ Submonoid.closure S) →
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℝ X)
      (_ : Nontrivial X) (_ : FiniteDimensional ℝ X)
      (_ : MeasurableSpace (X →L[ℝ] X)) (_ : BorelSpace (X →L[ℝ] X))
      (P : U → X →L[ℝ] X) (r : ℕ) (C : ℝ), 0 < r ∧
      Measurable (P ∘ read) ∧ SIP ν (P ∘ read) ∧
      (∀ w : List U, |logOp P w - r * logOp T w| ≤ C) ∧
      (∀ u c, TwoSided (T u) c → TwoSided (P u) (r * c + C))

/-- The past and future limits for an iid SIP law, in signed unit
representatives. This is the two-sided realization of the stationary
measures from Benoist–Quint, Section 4 and Remark 4.10. -/
def Directions (ν : Measure D) [IsProbabilityMeasure ν] :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    (A : D → X →L[ℝ] X), Measurable A → MatrixMoment ν A → SIP ν A →
    ∃ x f, NaturalPair ν id A x f

/-- Benoist–Quint, Proposition 4.9, for the action and its transpose.
The two drift numbers are unrelated in this hypothesis. The scalar
factor r is just a rescaling of the one-step centering identity. -/
def BQ9 (ν : Measure D) [IsProbabilityMeasure ν] :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    (A : D → X →L[ℝ] X), Measurable A → MatrixMoment ν A → SIP ν A →
    ∀ r : ℝ, 0 < r → ∃ ψ φ a b K L, Bias ν A ψ r a K ∧ Bias ν (transpose ∘ A) φ r b L

/-- Non-charging of proper hyperplanes and Péneau, Corollary 1.5 (9)
for the two individual stationary measures. The estimates are only at
fixed hyperplanes and have no joint or conditional content. -/
def Peneau (ν : Measure D) [IsProbabilityMeasure ν] :=
  ∀ (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Nontrivial X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (X →L[ℝ] ℝ)] [BorelSpace (X →L[ℝ] ℝ)]
    (A : D → X →L[ℝ] X), Measurable A → MatrixMoment ν A → SIP ν A →
    ∀ x f, NaturalPair ν id A x f →
    ∃ M N, Regular (Tape.Law ν) x M ∧ Regular (Tape.Law ν) f N

/-- One common set of literature hypotheses for every observation
of a given one-step law. The universe of the observed alphabet is
allowed to be different from that of the finite-dimensional spaces. -/
structure References (ν : Measure D) [IsProbabilityMeasure ν] : Prop where
  reduction : ∀ (U : Type*) (read : D → U), BQ13.{u} ν read
  directions : Directions.{u} ν
  centering : BQ9.{u} ν
  angles : Peneau.{u} ν

end FlagRecovery.Barrier.Passage.Sharp
end
