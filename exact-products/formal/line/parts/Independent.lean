import CountableLine.Inputs
import CutOverlaps.LineBernoulli
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Report
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : Law A} {S : Similarities A E}
variable [Countable A]

namespace UniformMaps

variable (ν : Measure A) [IsProbabilityMeasure ν]

def productSource : Law A where
  μ := Line.independent ν
  erg := (Line.bernoulli ν).ergodic one_ne_zero
  ac := by rw [Line.independent_splice]

omit [Countable A] [Nonempty A] [MeasurableSingletonClass A] in
theorem product_pair : (productSource ν).pair =
    (productSource ν).pair.fst.prod (productSource ν).pair.snd := by
  let p := productSource ν
  have e : (joint p.μ 0).map (CommonStates.Process.cut 0) =
      p.pair.fst.prod p.pair.snd := by
    have z : CommonStates.Process.cut 0 ∘ splice 0 =
        (Prod.map past future : Path A × Path A → Stream A × Stream A) := by
      funext u
      apply Prod.ext <;> funext i
      · change splice 0 u (-(i:ℤ)-1) = u.1 (-(i:ℤ)-1)
        simp [splice,show -(i:ℤ)-1 < 0 by omega]
      change splice 0 u (0+i) = u.2 (0+i)
      simp [splice]
    rw [joint,Measure.map_map (CommonStates.Process.m_cut _) (measurable_splice _),z,
      ←Measure.map_prod_map p.μ p.μ past_m future_m,Law.pair,Measure.fst,Measure.snd,
      Measure.map_map measurable_fst (CommonStates.Process.m_cut _),
      Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
    rfl
  have eq : joint p.μ 0 = p.μ := Line.independent_splice ν _
  rw [eq] at e
  exact e

omit [Countable A] [Nonempty A] [MeasurableSingletonClass A] in
theorem trivial_product : CommonStates.Readout.Trivial (productSource ν).pair := by
  let p := productSource ν
  intro U hU
  apply CommonStates.Readout.trivial_below_fifth p.domination
    (show (0:ℝ) < 1 / 5 by norm_num) _ hU
  intro t ht
  unfold p
  rw [← product_pair]
  have z : {x | t < |((productSource ν).pair.rnDeriv (productSource ν).pair x).toReal - 1|} =ᵐ[
      (productSource ν).pair] (∅ : Set _) := by
    filter_upwards [(productSource ν).pair.rnDeriv_self] with x hx
    change (t < |((productSource ν).pair.rnDeriv (productSource ν).pair x).toReal - 1|) = False
    simp [hx,ht.le]
  rw [measureReal_congr z,measureReal_empty,mul_zero]

omit [Countable A] [Nonempty A] [MeasurableSingletonClass A] in
theorem initial_letter :
    MeasurePreserving (fun x : Path A ↦ x 0) (productSource ν).μ ν :=
  ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : ℤ ↦ ν) 0⟩

omit [Countable A] [Nonempty A] in
lemma letter_mass (i : A) :
    (productSource ν).μ {x | x 0 = i} = ν {i} :=
  (initial_letter ν).measure_preimage (measurableSet_singleton i).nullMeasurableSet

omit [Countable A] [Nonempty A] in
lemma product_entropy (ent : Integrable (fun i ↦ bits (ν.real {i})) ν) :
    FiniteCost (productSource ν).μ (letter A) := by
  have u := ((initial_letter ν).integrable_comp ent.1).mpr ent
  have h : info (productSource ν).μ (letter A) =
      (fun i ↦ bits (ν.real {i})) ∘ (fun x : Path A ↦ x 0) := by
    funext x
    change bits (((productSource ν).μ {w | w 0 = x 0}).toReal) = _
    rw [letter_mass ν]
    rfl
  unfold FiniteCost
  rwa [h]

/-- The iid conclusion uses only the one-letter law, contraction data
and the finite logarithmic moment. Products are read on the affine hull. -/
theorem iid_dimension (g : SimInput A E) (u : Uniform g)
    (pos : ∀ i, ν {i} ≠ 0) (ent : Integrable (fun i ↦ bits (ν.real {i})) ν)
    (loss : Integrable (fun i ↦ -Real.log (g.r i)) ν)
    (dim : Module.finrank ℝ E = 1) :
    let p := productSource ν
    let χ := ∫ i, -Real.log (g.r i) ∂ν
    Tendsto (fun n : ℕ => (system u).entropy p ⊥ n / n) atTop
      (𝓝 ((system u).speed p ⊥)) ∧
    Ball.Hausdorff (p.μ.map g.Y) (min 1 ((system u).speed p ⊥ / χ)) ∧
    (system u).hn p - (system u).hV p ⊥ = min χ ((system u).speed p ⊥) := by
  have h := dimension u (productSource ν) (trivial_product ν)
    (fun i ↦ by rw [letter_mass]; exact pos i) (product_entropy ν ent)
    (((initial_letter ν).integrable_comp loss.1).mpr loss).2 dim
  have e : Trip.chi (productSource ν) g.r = ∫ i, -Real.log (g.r i) ∂ν := by
    unfold Trip.chi
    simpa only [Function.comp_def] using
      integral_map (initial_letter ν).measurable.aemeasurable
        (show AEStronglyMeasurable (fun i ↦ -Real.log (g.r i))
          ((productSource ν).μ.map (fun x ↦ x 0)) by rw [(initial_letter ν).map_eq]; exact loss.1)
      |>.symm.trans (congrArg (fun m ↦ ∫ i, -Real.log (g.r i) ∂m) (initial_letter ν).map_eq)
  rw [e] at h
  exact h

end UniformMaps
end CutOverlaps.History.Junction
end
