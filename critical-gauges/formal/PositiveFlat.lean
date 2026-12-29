import PositiveWalk

/-! Trace rigidity at the original times, using the actual first-return law
on the lifted space. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}

open Critical.Selected (diagonalMean)
variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    {X : Type} [MeasurableSpace X] {p : Measure X} [IsProbabilityMeasure p]
    {a : ℕ → (ℕ → X) → Fin d → ℝ}
variable [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {g : X → I} (D : Walk p a g q) (u : Fin d → ℝ) (b : X → ℝ)

include D in
theorem Walk.flat
    (clt : ReductiveInput d)
    (borel : ∀ n, Measurable fun y => withCentre u y n)
    (mb : Measurable b) (sb : MemLp b 2 p)
    (bound : ∀ᵐ x ∂iid p, ∃ B : ℝ, ∀ n,
      |diagonalMean (a n x) u - ∑ i ∈ Finset.range n, b (x i)| ≤ B) :
    ∃ t : ℝ, u = t • (1 : Fin d → ℝ) := by
  have mt := D.tag_measurable u b mb
  letI : IsProbabilityMeasure (p.map (D.tag u b)) := Measure.isProbabilityMeasure_map mt.aemeasurable
  have mz : Measurable (D.central u b) := (measurable_const.mul D.ms).sub mb
  have sz : MemLp (D.central u b) 2 p := (D.ss.const_mul _).sub sb
  have B : Measurable (budget D.cost) :=
    (D.mc.comp measurable_fst).add measurable_snd.abs
  have law : MeasurePreserving (fun x : ℕ → X => D.tag u b ∘ x) (iid p)
      (iid (p.map (D.tag u b))) := Tape.observe p mt
  refine returned_flat (q := fun z : I × ℝ => q z.1) law
    clt u borel (boost_cont D.C D.ct) (D.hq.comp continuous_fst)
    (boost_join D.C D.one D.app) (D.tag_dense u b mb) B
    (boost_finite D.mg mz D.mc D.sc sz) ?_ ?_
  · intro w
    have h := boost_bound D.pos w.val
    refine ⟨h.1,fun i => (D.bound _ ?_ i).trans h.2⟩
    rw [state_map]
    exact w.property.2.2
  · filter_upwards [bound] with x hx
    obtain ⟨B',hB⟩ := hx
    refine ⟨B',fun n hn => ?_⟩
    rw [D.residual u b x n hn]
    exact hB n

end Critical.Returns
