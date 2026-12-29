import SharpInnovation
import PriceModel
import DiagonalPrices

/-! The time-zero atom and its centered score on the canonical
two-sided iid space. Zero conditional atoms never occur on a draw. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A]
    [Nonempty A] [StandardBorelSpace A] [Countable A]
    {p : Measure (M × A)} [IsProbabilityMeasure p]
    {d : ℕ} {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {π : W → Paths M A} {shift : W ≃ᵐ W} {past : Past W}

abbrev World (M A : Type) := ℤ → M × A

def path (w : World M A) : Paths M A := (fun i => (w i).1,fun i => (w i).2)

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem letter (w : World M A) (i : ℕ) :
    pack (path w) i = (Tape.shift^[i] w) 0 := by
  rw [Tape.shift_iter,zero_add]
  rfl

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem path_law (p : Measure (M × A)) [IsProbabilityMeasure p] :
    MeasurePreserving path (Tape.Law p) (marked p) :=
  (show MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow M A ℕ)
    (Critical.Selected.stream p) (marked p) from ⟨(MeasurableEquiv.measurable _),rfl⟩).comp
      (Tape.reindex p (e := fun i : ℕ => (i:ℤ)) (fun _ _ h => Int.ofNat_inj.mp h))

omit [Nonempty A] [StandardBorelSpace A] [Countable A] [IsProbabilityMeasure ν] in
theorem first_law (law : MeasurePreserving π ν (marked p)) :
    MeasurePreserving (fun w => pack (π w) 0) ν p :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => p) 0).comp ((packed p).comp law)

def mass (p : Measure (M × A)) [IsProbabilityMeasure p] (t : M × A) :=
  (p.condKernel t.1).real {t.2}

theorem mass_measurable : Measurable (mass p) := by
  apply measurable_from_prod_countable_left
  intro a
  exact (p.condKernel.measurable_coe (measurableSet_singleton a)).ennreal_toReal

theorem mass_pos (p : Measure (M × A)) [IsProbabilityMeasure p] :
    ∀ᵐ t ∂p, 0 < mass p t := by
  have l := first_law (π := id) (MeasurePreserving.id (marked p))
  have ae : ∀ᵐ t ∂(marked p).map (fun y => pack (id y) 0), 0 < mass p t := by
    apply (ae_map_iff l.measurable.aemeasurable
      (measurableSet_lt measurable_const mass_measurable)).mpr
    filter_upwards [marked_feasible p] with y hy
    exact ENNReal.toReal_pos (hy 0) (measure_ne_top _ _)
  rw [l.map_eq] at ae
  exact ae

def surprise (p : Measure (M × A)) [IsProbabilityMeasure p] (t : M × A) :=
  -Real.log (mass p t)

theorem surprise_measurable : Measurable (surprise p) := mass_measurable.log.neg

omit [Nonempty A] [StandardBorelSpace A] [Countable A] in
theorem letter_tick {f : M × A → ℝ} {b : ℝ} (mf : Measurable f)
    (sq : MemLp f 2 p) (mean : (∫ t, f t ∂p) = b) :
    ∃ z : Lp ℝ 2 (Tape.Law p), Tick Tape.past Tape.shift z ∧
      ∀ᵐ w ∂Tape.Law p, ∀ i : ℕ, z (Tape.shift^[i] w) = f (pack (path w) i) - b := by
  have law := Tape.new_left p
  let g := fun w : World M A => f (w 0) - b
  have sg : MemLp g 2 (Tape.Law p) := (sq.comp_measurePreserving law.law).sub (memLp_const b)
  refine ⟨sg.toLp g,⟨g,(mf.comp law.adapted).sub measurable_const,sg.coeFn_toLp.symm,?_⟩,?_⟩
  · apply past_test (Tape.forward p).le (measurable_const (a := ())) law.law law.fresh
      (F := fun _ t => f t - b) ((mf.comp measurable_snd).sub measurable_const)
      (sg.integrable (by norm_num))
    exact ae_of_all _ fun _ => by
      rw [integral_sub (sq.integrable (by norm_num)) (integrable_const _),mean]
      simp
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [((Tape.shift_law p).iterate i).quasiMeasurePreserving.ae sg.coeFn_toLp] with w hw
  rw [letter]
  exact hw

end Critical.Selected.Spectral
end
