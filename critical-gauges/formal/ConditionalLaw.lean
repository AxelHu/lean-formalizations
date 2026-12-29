import MarkedLaw

/-! The entire conditional sequence law for a product of marked pairs,
including all conditional cylinder bills on one set of environments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Measure Filter Topology Set Function
open scoped ENNReal unitInterval ProbabilityTheory
namespace Critical.Selected

variable {M A : Type*} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A]

def marked (p : Measure (M × A)) [IsProbabilityMeasure p] :=
  (stream p).map (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ)

instance marked_prob (p : Measure (M × A)) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (marked p) :=
  Measure.isProbabilityMeasure_map (MeasurableEquiv.measurable _).aemeasurable

theorem conditional_stream (p : Measure (M × A)) [IsProbabilityMeasure p] :
    (marked p).fst = stream p.fst ∧
      ∀ᵐ m ∂(marked p).fst, (marked p).condKernel m =
        infinitePi (fun i => p.condKernel (m i)) := by
  obtain ⟨g,mg,_,law,each⟩ := map_marks p
  let P := stream p.fst
  let Q := stream (volume : Measure I)
  let draw (z : (ℕ → M) × (ℕ → I)) (i : ℕ) := g (z.1 i) (z.2 i)
  have md : Measurable draw := by
    apply measurable_pi_lambda
    intro i
    let read := fun z : (ℕ → M) × (ℕ → I) => (z.1 i,z.2 i)
    exact mg.comp (show Measurable read by unfold read; fun_prop)
  let D := fun m : ℕ → M => infinitePi fun i => p.condKernel (m i)
  have eq (m : ℕ → M) (s : Set (ℕ → A)) (hs : MeasurableSet s) :
      D m s = Q (Prod.mk m ⁻¹' (draw ⁻¹' s)) := by
    unfold D
    rw [← (each m).map_eq, Measure.map_apply (each m).measurable hs]
    rfl
  have mk : Measurable D := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp_rw [eq _ s hs]
    exact measurable_measure_prodMk_left (hs.preimage md)
  let κ : Kernel (ℕ → M) (ℕ → A) := ⟨D,mk⟩
  haveI : IsMarkovKernel κ := ⟨fun m => by change IsProbabilityMeasure (D m); unfold D; infer_instance⟩
  have split : marked p = P ⊗ₘ κ := by
    have zlaw : (P.prod Q).map (fun z => (z.1,draw z)) = marked p := by
      unfold marked
      rw [← law.map_eq,Measure.map_map (MeasurableEquiv.measurable _) law.measurable]
      rfl
    rw [← zlaw]
    ext s hs
    have ms := measurable_fst.prodMk md
    rw [Measure.map_apply ms hs,Measure.prod_apply (hs.preimage ms),Measure.compProd_apply hs]
    apply lintegral_congr
    intro m
    exact (eq m (Prod.mk m ⁻¹' s) (hs.preimage measurable_prodMk_left)).symm
  have fst : (marked p).fst = P := by rw [split,Measure.fst_compProd]
  have prod : marked p = (marked p).fst ⊗ₘ κ := by rw [fst]; exact split
  exact ⟨fst,(eq_condKernel_of_measure_eq_compProd κ prod).mono fun _ e => e.symm⟩

end Critical.Selected
