import SharpBoth
import SharpTuple

/-!
## The full-support formulation

The finite quotient, diagonal flags, common stationary model, drift
matching and formula for the numerical coefficient are all conclusions.
The only outside inputs are single-action literature and the two
probabilistic invariance principles.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

universe u v w
variable {I : Type v} {J : Type w} {K : Type*} [Fintype J] [Fintype K] [Nonempty K]
  [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {m : I → ℝ}
  {V : J → Type u} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  [∀ j, Nontrivial (V j)] [∀ j, FiniteDimensional ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {a : K → J → ℝ} {L : J → ℝ}

/-- Formula in natural-log L² coordinates with the binary conversion
and the square root of mean return time included in jointValue. -/
def Formula (p : Measure I) [IsProbabilityMeasure p] (T : ∀ j, I → V j →L[ℝ] V j)
    (a : K → J → ℝ) (L : J → ℝ) (κ : ℝ) :=
  ∃ (G : Type (max u w)) (_ : Group G) (_ : TopologicalSpace G)
    (_ : IsTopologicalGroup G) (_ : DiscreteTopology G) (_ : Finite G)
    (q : I → G) (hq : Continuous q) (B C : J → Set (ℝ × Lp ℝ 2 (Tape.spaceLaw p))),
    (∀ j, SimpleFlag (grouped p q T j)) ∧
    (∀ j, Tape.Twins (iid p) (readLoop p hq) (grouped p q T j) (B j) (C j)) ∧
    Critical a (lifted B) (fun j => meanTime p q * L j) ∧
    κ = jointValue a B L (meanTime p q) ∧ κ = jointValue a C L (meanTime p q)

theorem full_joint (full : p.support = Set.univ) (hp : ∀ j, Continuous (T j))
    (sq : Second p T m) (zero : AtZero p T a L)
    (ref : References.{u,v,v} (iid p)) (principles : Principles (Tape.spaceLaw p)) :
    ∃ κ, Formula p T a L κ ∧ Simultaneous p T a κ ∧ Simultaneous p (dualFamily T) a κ := by
  obtain ⟨G,grp,top,tg,disc,fin,q,hq,flags⟩ := sq.flags full hp
  choose B C trees using fun j =>
    (flags j).paired (original_trace p q (hp j)) (sq.controlled q j)
      sq.measurable sq.square hq ref
  obtain ⟨tie,e,l,r⟩ := Tape.oriented hp sq zero hq trees principles
  exact ⟨_,⟨G,grp,top,tg,disc,fin,q,hq,B,C,flags,trees,tie,rfl,e.symm⟩,l,r⟩

end FlagRecovery.Barrier.Passage.Sharp
end
