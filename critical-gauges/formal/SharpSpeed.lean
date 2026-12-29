import SharpVisits
import SharpStream
import Mathlib.Probability.Independence.InfinitePi

/-!
## The return clock and the original second moment

The mean return time is the only clock parameter. Its finiteness and
positivity, the strong law and the moment of every return budget follow
from the original law. No exponential moment of the matrices is used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem stream_average {f : X → X} {g : X → ℝ}
    (mf : MeasurePreserving f μ μ) (mg : Measurable g) (ig : Integrable g μ)
    (ind : IndepFun g f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, stream f g x i) / n) atTop
      (𝓝 (∫ x, g x ∂μ)) := by
  haveI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map mg.aemeasurable
  have law := stream_law (ν := μ.map g) mf ⟨mg,rfl⟩ ind
  let Y := fun i : ℕ => g ∘ f^[i]
  have meas : ∀ i, Measurable (Y i) := fun i => mg.comp (mf.iterate i).measurable
  have eq (i : ℕ) : μ.map (Y i) = μ.map g := by
    rw [show Y i = g ∘ f^[i] from rfl,← Measure.map_map mg (mf.iterate i).measurable,
      (mf.iterate i).map_eq]
  have indep : iIndepFun Y μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map meas]
    exact law.map_eq.trans (by
      unfold iid
      congrm Measure.infinitePi fun i => ?_
      exact (eq i).symm)
  have ident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i =>
    ⟨(meas i).aemeasurable,(meas 0).aemeasurable,(eq i).trans (eq 0).symm⟩
  exact strong_law_ae_real Y ig (fun _ _ h => indep.indepFun h) ident

variable {I G J D Ω : Type*} [Group G]
  [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I] [SecondCountableTopology I]
  {p : Measure I} [IsProbabilityMeasure p] {q : I → G}
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]

def meanTime (p : Measure I) [IsProbabilityMeasure p] (q : I → G) :=
  ∫ u, (firstReturn q u : ℝ) ∂iid p

theorem mean_pos (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    0 < meanTime p q := by
  have low : ∀ᵐ u ∂iid p, (1:ℝ) ≤ (firstReturn q u : ℝ) :=
    (returns_ae hq p).mono fun _ pos => by exact_mod_cast pos
  have le := integral_mono_ae (integrable_const (1:ℝ)) (return_integrable hq p) low
  exact zero_lt_one.trans_le (by simpa [meanTime] using le)

theorem times_speed (hq : Continuous q) (p : Measure I) [IsProbabilityMeasure p] :
    ∀ᵐ u ∂iid p, Tendsto (fun n : ℕ => (times q u n : ℝ)/n) atTop (𝓝 (meanTime p q)) := by
  have cast := measurable_of_countable (fun n : ℕ => (n : ℝ))
  have h := stream_average (advance_law hq p) (cast.comp (measurable_return hq))
    (return_integrable hq p) ((length_independent hq p).comp cast measurable_id)
  simpa only [times,Nat.cast_sum,stream,Function.comp_apply,meanTime] using h

variable [MeasurableSpace Ω] {ρ : Measure Ω} {w : Ω → ℕ → I}
  {m : I → ℝ}

theorem budget_law (law : MeasurePreserving w ρ (iid p)) (hq : Continuous q)
    (hm : Measurable m) (n : ℕ) :
    IdentDistrib (fun x => budget (m ∘ w x) (times q (w x)) n)
      (fun x => budget (m ∘ w x) (times q (w x)) 0) ρ ρ := by
  have ms := measurable_stopped hm (measurable_return hq)
  let f := stopped m (firstReturn q)
  have val (i : ℕ) : ρ.map (fun x => f ((advance q)^[i] (w x))) = (iid p).map f := by
    have mp := ((advance_law hq p).iterate i).comp law
    rw [← mp.map_eq,Measure.map_map ms mp.measurable]
    rfl
  simp_rw [budget_eq]
  exact ⟨(ms.comp (((advance_law hq p).iterate n).comp law).measurable).aemeasurable,
    (ms.comp law.measurable).aemeasurable,(val n).trans (val 0).symm⟩

end FlagRecovery.Barrier.Passage.Sharp
end
