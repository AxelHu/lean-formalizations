import SharpPaths
import SharpDual

/-!
## Identification of both clocks with their actual matrix products
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape
open Address

variable {I G J : Type*} [Group G] {q : I → G}
  [MeasurableSpace I] [TopologicalSpace I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
  {p : Measure I} [IsProbabilityMeasure p]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {m : I → ℝ} {T : ∀ j, I → V j →L[ℝ] V j}

theorem left_clock (s : Second p T m) (hq : Continuous q) :
    Excursion (spaceLaw p) q (leftPath q) (letters p hq) T (grouped p q T)
      (fun x => times q (leftPath q x)) (fun x => m ∘ leftPath q x) (meanTime p q) := by
  have e := s.clock (left_law p hq) hq
  refine { e with letters := ?_ }
  filter_upwards [e.letters,left_read p hq] with x h eq
  rw [← funext eq]
  exact h

theorem right_clock [∀ j, FiniteDimensional ℝ (V j)] (s : Second p T m) (hq : Continuous q) :
    Excursion (spaceLaw p) q⁻¹ (rightPath q) (opposite p hq)
      (dualFamily T) (dualFamily (grouped p q T))
      (fun x => times q⁻¹ (rightPath q x)) (fun x => m ∘ rightPath q x) (meanTime p q) := by
  have hi : Continuous q⁻¹ := hq.inv
  have e := s.dual.clock (right_law p hq) hi
  rw [← turn_mean p hq]
  refine { e with letters := ?_ }
  filter_upwards [e.letters,right_read p hq] with x h eq
  intro j n
  rw [← h j n,Function.comp_apply,Function.comp_apply,eq n]
  exact (transpose_prod (T j) (opposite p hq x n).val).symm

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
