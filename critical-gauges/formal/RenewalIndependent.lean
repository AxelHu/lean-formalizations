import RenewalPositions
import RenewalLoss

/-! Entropy of independent reports. The reported objects can be maps of
an arbitrary set. Countability is required only for the actual reports. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace Renewal

namespace Report

variable {Ω Δ I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
    {μ : Measure Ω} {ν : Measure Δ} {X : Report Ω I} {Y : Report Δ J}

def both (X : Report Ω I) (Y : Report Δ J) : Report (Ω × Δ) (I × J) :=
  (X.pull measurable_fst).pair (Y.pull measurable_snd)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] in
theorem mass_both (X : Report Ω I) (Y : Report Δ J) (i : I) (j : J) :
    mass (μ.prod ν) (X.both Y) (i,j) = mass μ X i * mass ν Y j := by
  have pre : (X.both Y).fibre (i,j) = X.fibre i ×ˢ Y.fibre j := by
    ext ⟨x,y⟩
    exact Prod.mk.injEq (X x) (Y y) i j |>.to_iff
  rw [mass,pre,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

variable [Countable I]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem transfer {u : Δ → Ω} (h : MeasurePreserving u ν μ) (X : Report Ω I) :
    FiniteCost ν (X.pull h.measurable) ↔ FiniteCost μ X := by
  have eq : info ν (X.pull h.measurable) = (info μ X) ∘ u := by
    funext y
    rw [info, mass_pull h]
    rfl
  rw [FiniteCost,FiniteCost,eq]
  exact h.integrable_comp (info_m μ X).aestronglyMeasurable

variable [Countable J]

theorem both_cost (x : FiniteCost μ X) (y : FiniteCost ν Y) :
    FiniteCost (μ.prod ν) (X.both Y) ∧
    H (μ.prod ν) (X.both Y) = H μ X + H ν Y := by
  have fx : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have gy : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have a := pull_cost fx x
  have b := pull_cost gy y
  have step : info (μ.prod ν) (X.both Y) =ᵐ[μ.prod ν]
      (fun z => info (μ.prod ν) (X.pull fx.measurable) z +
        info (μ.prod ν) (Y.pull gy.measurable) z) := by
    filter_upwards [fx.quasiMeasurePreserving.ae (live μ X),
      gy.quasiMeasurePreserving.ae (live ν Y)] with z hx hy
    change bits (mass (μ.prod ν) (X.both Y) (X z.1, Y z.2)) = _
    rw [mass_both,info,info, mass_pull fx, mass_pull gy]
    exact bits_mul hx hy
  refine ⟨(Integrable.add a.1 b.1).congr step.symm,?_⟩
  rw [H,integral_congr_ae step, integral_add a.1 b.1]
  exact congrArg₂ (· + ·) a.2 b.2

end Report

abbrev identityReport (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] :=
  Report.point (measurable_id : Measurable (@id A))

end Renewal
end
