import SpectralLine

/-! A past random variable is independent of the limiting forward
direction. A nonconcentration input for each fixed limiting
direction may thus be used for the random one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
namespace Critical.Selected.Spectral

variable {I X : Type*} [MeasurableSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] {p : Measure I} [IsProbabilityMeasure p] {P : I → X →L[ℝ] X}
    {x : (ℤ → I) → X}

def tailPath (w : ℤ → I) (n : ℕ) := w n

theorem tailPath_law (p : Measure I) [IsProbabilityMeasure p] :
    MeasurePreserving tailPath (Tape.Law p) (Critical.Selected.stream p) :=
  Tape.reindex p (e := fun i : ℕ => (i:ℤ)) (fun _ _ h => Int.ofNat_inj.mp h)

theorem past_indep {V : Type*} [MeasurableSpace V] {x : (ℤ → I) → V}
    (mx : Measurable[Tape.past.sets] x) :
    IndepFun tailPath x (Tape.Law p) := by
  have a : Measurable[Tape.field {i | 0 ≤ i}] (tailPath (I := I)) := by
    letI : MeasurableSpace (ℤ → I) := Tape.field {i | 0 ≤ i}
    exact measurable_pi_lambda _ fun i => Tape.coord (show (i:ℤ) ∈ {i : ℤ | 0 ≤ i} from Int.natCast_nonneg _)
  have ind := Tape.field_indep p (s := {i | 0 ≤ i}) (t := {i | i < 0})
    (Set.disjoint_left.mpr fun i hi ht => (not_lt.mpr (show 0 ≤ i from hi)) ht)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left ind a.comap_le) mx.comap_le

theorem past_future {V : Type*} [MeasurableSpace V] {x : (ℤ → I) → V}
    (mx : Measurable[Tape.past.sets] x) {U : (ℕ → I) → V → Prop}
    (mU : MeasurableSet {t : (ℕ → I) × V | U t.1 t.2})
    (fixed : ∀ᵐ s ∂Critical.Selected.stream p, ∀ᵐ w ∂Tape.Law p, U s (x w)) :
    ∀ᵐ w ∂Tape.Law p, U (tailPath w) (x w) := by
  have law := tailPath_law p
  have m := mx.mono (Tape.forward p).le le_rfl
  have joint := (indepFun_iff_map_prod_eq_prod_map_map law.measurable.aemeasurable
    m.aemeasurable).mp (past_indep (p := p) mx)
  rw [law.map_eq] at joint
  apply (ae_map_iff (μ := Tape.Law p) (law.measurable.prodMk m).aemeasurable
    (p := fun t : (ℕ → I) × V => U t.1 t.2) mU).mp
  rw [joint]
  apply (Measure.ae_prod_iff_ae_ae mU).mpr
  filter_upwards [fixed] with s hs
  have u : MeasurableSet {v | U s v} := mU.preimage measurable_prodMk_left
  exact (ae_map_iff m.aemeasurable u).mpr hs

end Critical.Selected.Spectral
end
