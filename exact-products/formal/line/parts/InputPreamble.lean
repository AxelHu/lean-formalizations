import CountableLine.Compatibility
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Report
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : Law A} {S : Similarities A E}
variable [Countable A]
