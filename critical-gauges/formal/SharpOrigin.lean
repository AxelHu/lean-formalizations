import SharpClocks
import SharpScalar

/-!
## Iterating a one-step stationary pair

All time-indexed adaptedness and independence facts are derived from
the single innovation and the past and future at time zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω D X F : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
    {θ : Ω ≃ᵐ Ω} {H : Past Ω}

abbrev history (θ : Ω ≃ᵐ Ω) (H : Past Ω) (i : ℕ) := H.sets.comap θ^[i]

def along (θ : Ω ≃ᵐ Ω) (f : Ω → F) (i : ℕ) := f ∘ θ^[i]

theorem PastAction.history_le (act : PastAction μ θ H) (i : ℕ) : history θ H i ≤ m :=
  (MeasurableSpace.comap_mono act.le).trans (θ.measurable.iterate i).comap_le

theorem PastAction.history_mono (act : PastAction μ θ H) : Monotone (history θ H) := by
  apply monotone_nat_of_le_succ
  intro i
  have inc := MeasurableSpace.comap_mono (g := (⇑θ)^[i]) act.increasing
  rw [MeasurableSpace.comap_comp] at inc
  rw [history,history,Function.iterate_succ']
  exact inc

theorem along_law [MeasurableSpace F] {g : Ω → F} (h : MeasurePreserving θ μ μ)
    (mg : Measurable g) (i : ℕ) : μ.map (along θ g i) = μ.map g := by
  rw [along,← Measure.map_map mg (h.iterate i).measurable,(h.iterate i).map_eq]

variable [IsProbabilityMeasure μ]

theorem pull_independent {g : Ω → Ω} (h : MeasurePreserving g μ μ)
    {M N : Past Ω}
    (mM : M.sets ≤ m) (mN : N.sets ≤ m) (ind : Indep M.sets N.sets μ) :
    Indep (M.sets.comap g) (N.sets.comap g) μ := by
  rw [indep_iff_forall_indepSet]
  rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  have ms := mM s hs
  have mt := mN t ht
  rw [indepSet_iff_measure_inter_eq_mul (h.measurable ms) (h.measurable mt) μ,
    ← Set.preimage_inter,h.measure_preimage (ms.inter mt).nullMeasurableSet,
    h.measure_preimage ms.nullMeasurableSet,h.measure_preimage mt.nullMeasurableSet]
  exact (ind.indepSet_of_measurableSet hs ht).measure_inter_eq_mul

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [MeasurableSpace (X →L[ℝ] X)] [MeasurableSpace (X →L[ℝ] ℝ)]
  {d : Ω → D} {P : D → X →L[ℝ] X} {x : Ω → X} {f : Ω → Covec X}

structure Origin (μ : Measure Ω) (θ : Ω ≃ᵐ Ω) (H : Past Ω) (d : Ω → D)
    (P : D → X →L[ℝ] X) (x : Ω → X) (f : Ω → Covec X) : Prop where
  step : Measurable[H.sets.comap θ] (P ∘ d)
  line : Measurable[H.sets] x
  dual : Measurable f
  future : Indep H.sets (MeasurableSpace.comap f inferInstance) μ
  unit : ∀ᵐ ω ∂μ, ‖f ω‖ = 1
  norm : ∀ᵐ ω ∂μ, ‖x ω‖ = 1
  forward : ∀ᵐ ω ∂μ, ∃ c : ℝ, c ≠ 0 ∧ P (d ω) (x ω) = c • x (θ ω)
  backward : ∀ᵐ ω ∂μ, ∃ c : ℝ, c ≠ 0 ∧ (f (θ ω)).comp (P (d ω)) = c • f ω

theorem Origin.stationary (h : Origin μ θ H d P x f) (act : PastAction μ θ H) :
    Stationary μ (history θ H) (stream θ d) P (along θ x) (along θ f) := by
  have keep := act.ergodic.toMeasurePreserving
  refine ⟨act.history_le,act.history_mono,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have mh := h.step.comp (comap_measurable (m := H.sets.comap θ) ((⇑θ)^[i]))
    rw [MeasurableSpace.comap_comp] at mh
    rw [history,Function.iterate_succ']
    exact mh
  · exact fun i => h.line.comp (comap_measurable ((⇑θ)^[i]))
  · exact fun i => h.dual.comp (keep.iterate i).measurable
  · intro i
    rw [along,← MeasurableSpace.comap_comp]
    exact pull_independent (M := H) (N := ⟨MeasurableSpace.comap f inferInstance⟩)
      (keep.iterate i) act.le h.dual.comap_le h.future
  · exact along_law keep h.dual
  · exact along_law keep (h.line.mono act.le le_rfl)
  · exact ae_all_iff.mpr fun i => (keep.iterate i).quasiMeasurePreserving.ae h.unit
  · exact ae_all_iff.mpr fun i => (keep.iterate i).quasiMeasurePreserving.ae h.norm
  · refine ae_all_iff.mpr fun i => ?_
    simp only [along,stream,Function.comp_apply,Function.iterate_succ_apply']
    exact (keep.iterate i).quasiMeasurePreserving.ae h.forward
  · refine ae_all_iff.mpr fun i => ?_
    simp only [along,stream,Function.comp_apply,Function.iterate_succ_apply']
    exact (keep.iterate i).quasiMeasurePreserving.ae h.backward

end FlagRecovery.Barrier.Passage.Sharp
end
