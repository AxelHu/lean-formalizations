import MarkedWords
import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! Marked i.i.d. laws. Marks can be continuous. A second independent
sequence of uniforms samples the conditional letter kernels, so that the
unconditional sequence is i.i.d. and each frozen conditional law is a
product, without a simultaneous choice of disintegration null sets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Filter Topology Set Function
open scoped ENNReal unitInterval ProbabilityTheory
namespace Critical.Selected

variable {M A B : Type*} [MeasurableSpace M] [MeasurableSpace A] [MeasurableSpace B]

abbrev stream (p : Measure M) [IsProbabilityMeasure p] :=
  infinitePi (fun _ : ℕ => p)

theorem pair_streams (p : Measure M) (q : Measure A)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
    MeasurePreserving (fun z : (ℕ → M) × (ℕ → A) => fun i => (z.1 i,z.2 i))
      ((stream p).prod (stream q)) (stream (p.prod q)) := by
  let zip (z : (ℕ → M) × (ℕ → A)) (i : ℕ) := (z.1 i,z.2 i)
  have mz : Measurable zip := by unfold zip; fun_prop
  refine ⟨mz,?_⟩
  symm
  apply (isProjectiveLimit_infinitePi (fun _ : ℕ => p.prod q)).unique
  intro s
  have rp : MeasurePreserving s.restrict (stream p) (.pi fun _ : s => p) :=
    ⟨s.measurable_restrict,infinitePi_map_restrict _⟩
  have rq : MeasurePreserving s.restrict (stream q) (.pi fun _ : s => q) :=
    ⟨s.measurable_restrict,infinitePi_map_restrict _⟩
  rw [Measure.map_map s.measurable_restrict mz]
  exact ((measurePreserving_arrowProdEquivProdArrow M A s
    (fun _ => p) (fun _ => q)).symm.comp (rp.prod rq)).map_eq

theorem lift_stream {p : Measure M} {q : Measure A}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {g : M → A}
    (h : MeasurePreserving g p q) :
    MeasurePreserving (fun z : ℕ → M => g ∘ z) (stream p) (stream q) := by
  refine ⟨measurable_pi_lambda _ fun i => h.measurable.comp (measurable_pi_apply i),?_⟩
  simpa only [stream,h.map_eq] using
    infinitePi_map_pi (fun _ : ℕ => p) (f := fun _ => g) (fun _ => h.measurable)

theorem map_marks (p : Measure (M × A)) [IsProbabilityMeasure p]
    [Nonempty A] [StandardBorelSpace A] :
    ∃ g : M → I → A, Measurable (uncurry g) ∧
      (∀ m, volume.map (g m) = p.condKernel m) ∧
      MeasurePreserving (fun z : (ℕ → M) × (ℕ → I) => fun i => (z.1 i,g (z.1 i) (z.2 i)))
        ((stream p.fst).prod (stream volume)) (stream p) ∧
      ∀ m : ℕ → M, MeasurePreserving (fun u : ℕ → I => fun i => g (m i) (u i))
        (stream volume) (infinitePi fun i => p.condKernel (m i)) := by
  obtain ⟨g,mg,dist⟩ := p.condKernel.exists_measurable_map_eq_unitInterval
  have each (m : M) : Measurable (g m) := mg.comp measurable_prodMk_left
  let G := fun z : M × I => (z.1,g z.1 z.2)
  have gm : Measurable G := measurable_fst.prodMk mg
  have gp : MeasurePreserving G (p.fst.prod volume) p := by
    refine ⟨gm,?_⟩
    ext s hs
    conv_rhs => rw [← p.disintegrate p.condKernel,Measure.compProd_apply hs]
    rw [Measure.map_apply gm hs,Measure.prod_apply (hs.preimage gm)]
    apply lintegral_congr
    intro m
    rw [← dist m,Measure.map_apply (each m) (hs.preimage measurable_prodMk_left)]
    rfl
  refine ⟨g,mg,dist,(lift_stream gp).comp (pair_streams p.fst volume),?_⟩
  intro m
  refine ⟨measurable_pi_lambda _ fun i => (each (m i)).comp (measurable_pi_apply i),?_⟩
  simpa only [stream,dist] using infinitePi_map_pi (fun _ : ℕ => (volume : Measure I))
    (f := fun i => g (m i)) (fun i => each (m i))

end Critical.Selected
