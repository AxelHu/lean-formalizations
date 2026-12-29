import ExcursionProducts
import ObservableTrace

/-! A bounded residual on the original stream is bounded at the common
positive-sign return times. Apply the reductive input to these returns. -/
noncomputable section
open MeasureTheory Measure Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp FlagRecovery.Barrier.Address
open Critical.Shuffle
open Critical.Selected (diagonalMean)
namespace Critical.Returns
variable {d : ℕ} {I G : Type} [Group G] {q : I → G} {r : List I → Torus d}

variable [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
    [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
    [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    {p : Measure I} [IsProbabilityMeasure p]

theorem returned_flat {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {W : Ω → ℕ → I} (law : MeasurePreserving W ν (iid p))
    (clt : ReductiveInput d) (u : Fin d → ℝ)
    (borel : ∀ n, Measurable fun y => withCentre u y n)
    (ct : ∀ n, Continuous fun x => r (readWord x n))
    (hq : Continuous q) (j : Joins q r)
    (dense : DenseIn entries (Set.range (fun w : Loop p q => (r w.val).1)))
    {m : I → ℝ} (hm : Measurable m) (sq : Integrable (fun i => m i ^ 2) p)
    (cost : ∀ w : Loop p q, |(r w.val).2| ≤ toll m w.val ∧
      ∀ i, |cartan (r w.val).1 i| ≤ toll m w.val)
    (bound : ∀ᵐ z ∂ν, let x := W z; ∃ B, ∀ n, state q (readWord x n) = 1 →
      |diagonalMean (cartan (r (readWord x n)).1) u + (r (readWord x n)).2| ≤ B) :
    ∃ t : ℝ, u = t • (1 : Fin d → ℝ) := by
  have rd := observation ct hq
  let μ := (iid p).map (emit q r)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map rd.measurable.aemeasurable
  have mom : Second μ := by
    refine ⟨ℕ → I, inferInstance, iid p, emit q r, stopped m (firstReturn q),
      ⟨rd.measurable,rfl⟩,return_square hq p hm sq,?_⟩
    filter_upwards [loop_ae hq p] with x hx
    obtain ⟨w,hw⟩ := hx
    have ok := cost w
    rw [hw,toll_prefix] at ok
    exact ok
  apply flat_of_bounded μ clt (derived ct hq j dense) mom u
  apply Critical.Selected.bounded_descend ((rd.law hq p).comp law) (withCentre u) borel
  filter_upwards [bound] with x hx
  obtain ⟨B,hB⟩ := hx
  refine ⟨B,fun n => ?_⟩
  change |diagonalMean (cartan (collect (stream (advance q) (emit q r) (W x)) n).1) u +
    (collect (stream (advance q) (emit q r) (W x)) n).2| ≤ B
  rw [assembled j]
  exact hB _ (return_one q (W x) n)

end Critical.Returns
