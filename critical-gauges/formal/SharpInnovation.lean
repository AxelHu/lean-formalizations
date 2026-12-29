import SharpBias

/-!
## From pointwise centering to conditional centering

An independent tape is integrated first. A past event and its random
unit vector are kept together as the other variable of the product.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω D X : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
  {H : Past Ω} {θ : Ω ≃ᵐ Ω} {d : Ω → D}

structure Innovation (μ : Measure Ω) (ν : Measure D) (θ : Ω ≃ᵐ Ω)
    (H : Past Ω) (d : Ω → D) : Prop where
  law : MeasurePreserving d μ ν
  fresh : Indep H.sets (MeasurableSpace.comap d inferInstance) μ
  adapted : Measurable[H.sets.comap θ] d

theorem past_test [MeasurableSpace X] {x : Ω → X}
    (le : H.sets ≤ m) (mx : Measurable[H.sets] x)
    (law : MeasurePreserving d μ ν) (ind : Indep H.sets (MeasurableSpace.comap d inferInstance) μ)
    {F : X → D → ℝ} (mf : Measurable (fun t : X × D => F t.1 t.2))
    (integ : Integrable (fun ω => F (x ω) (d ω)) μ)
    (center : ∀ᵐ ω ∂μ, (∫ u, F (x ω) u ∂ν) = 0)
    (s : Set Ω) (hs : MeasurableSet[H.sets] s) : (∫ ω in s, F (x ω) (d ω) ∂μ) = 0 := by
  let y := fun ω => (s.indicator (fun _ => (1:ℝ)) ω,x ω)
  have my : Measurable[H.sets] y := (measurable_const.indicator hs).prodMk mx
  have mg := my.mono le le_rfl
  have ip : IndepFun y d μ := indep_of_indep_of_le_left ind my.comap_le
  have eq := (indepFun_iff_map_prod_eq_prod_map_map mg.aemeasurable
    law.measurable.aemeasurable).mp ip
  rw [law.map_eq] at eq
  let G := fun z : (ℝ × X) × D => z.1.1 * F z.1.2 z.2
  have mG : Measurable G :=
    measurable_fst.fst.mul (mf.comp (measurable_fst.snd.prodMk measurable_snd))
  have val : G ∘ (fun ω => (y ω,d ω)) = s.indicator (fun ω => F (x ω) (d ω)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [G,y,h]
  have md := (mg.prodMk law.measurable).aemeasurable (μ := μ)
  have gi : Integrable G ((μ.map y).prod ν) := by
    rw [← eq,integrable_map_measure mG.aestronglyMeasurable md,val]
    exact integ.indicator (le s hs)
  rw [← integral_indicator (le s hs),← val]
  change (∫ ω, G (y ω,d ω) ∂μ) = _
  rw [← integral_map md mG.aestronglyMeasurable,eq,integral_prod G gi,
    integral_map mg.aemeasurable mG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  apply integral_eq_zero_of_ae
  filter_upwards [center] with ω h
  change (∫ u, (y ω).1 * F (x ω) u ∂ν) = 0
  rw [integral_const_mul,h,mul_zero]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] X)]
    {A : D → X →L[ℝ] X} {ψ : X → ℝ} {r a K : ℝ} {x : Ω → X}

theorem Bias.tick (b : Bias ν A ψ r a K) (mA : Measurable A) (moment : MatrixMoment ν A)
    (act : PastAction μ θ H) (fresh : Innovation μ ν θ H d)
    (mx : Measurable[H.sets] x) (unit : ∀ᵐ ω ∂μ, ‖x ω‖ = 1) :
    ∃ z : Lp ℝ 2 μ, Tick H θ z ∧
      ∀ᵐ ω ∂μ, z ω = score A ψ r a (x ω) (d ω) := by
  let f := fun ω => score A ψ r a (x ω) (d ω)
  have sq : MemLp f 2 μ := b.square mA moment fresh.law (mx.mono act.le le_rfl) unit
  refine ⟨sq.toLp f, ⟨f,?_,(sq.coeFn_toLp).symm,?_⟩,sq.coeFn_toLp⟩
  · have mad : Measurable[H.sets.comap θ] (fun ω => (x ω,d ω)) :=
      (mx.mono act.increasing le_rfl).prodMk fresh.adapted
    have ms := (b.score_measurable mA).comp mad
    exact ms
  · exact past_test act.le mx fresh.law fresh.fresh (F := score A ψ r a) (b.score_measurable mA)
      (sq.integrable (by norm_num)) (unit.mono fun _ e => b.center _ e)

namespace Tape

theorem new_left (ν : Measure D) [IsProbabilityMeasure ν] :
    Innovation (Law ν) ν shift past (fun ω => ω 0) := by
  refine ⟨measurePreserving_eval_infinitePi _ _,?_,?_⟩
  · exact indep_of_indep_of_le_right (field_indep ν
      (show Disjoint {i : ℤ | i < 0} {0} by simp)) (coord (Set.mem_singleton 0)).comap_le
  · rw [next]
    exact coord (show 0 ∈ {i : ℤ | i ≤ 0} from le_refl (0:ℤ))

theorem new_right (ν : Measure D) [IsProbabilityMeasure ν] :
    Innovation (Law ν) ν shift.symm future (fun ω => ω 0) := by
  refine ⟨measurePreserving_eval_infinitePi _ _,?_,?_⟩
  · exact indep_of_indep_of_le_right (field_indep ν
      (show Disjoint {i : ℤ | 0 < i} {0} by simp)) (coord (Set.mem_singleton 0)).comap_le
  · rw [prev]
    exact coord (show 0 ∈ {i : ℤ | 0 ≤ i} from le_refl (0:ℤ))

end Tape
end FlagRecovery.Barrier.Passage.Sharp
end
