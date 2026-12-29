import SharpPair

/-!
## Fixed hyperplanes for the two oriented pairs

Only separate, uniform estimates on the stationary marginals are needed.
No integral or angle bound depending on the other random direction is
assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]

structure Regular (μ : Measure Ω) (x : Ω → X) (M : ℝ) : Prop where
  avoids : ∀ g : Covec X, g ≠ 0 → ∀ᵐ v ∂μ.map x, g v ≠ 0
  bound : ∀ g : Covec X, ‖g‖ = 1 →
    (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map x) ≤ ENNReal.ofReal M

variable [MeasurableSpace (X →L[ℝ] ℝ)]

structure Marginals (μ : Measure Ω) (x : Ω → X) (f : Ω → Covec X) (M : ℝ) : Prop where
  avoids : ∀ v : X, v ≠ 0 → ∀ᵐ g ∂μ.map f, g v ≠ 0
  bound : ∀ᵐ g ∂μ.map f,
    (∫⁻ v, ENNReal.ofReal ((Real.log |g v|)^2) ∂μ.map x) ≤ ENNReal.ofReal M

omit [NormedSpace ℝ X] [MeasurableSpace (X →L[ℝ] ℝ)] [IsProbabilityMeasure μ] in
theorem image_unit [BorelSpace X] {x : Ω → X} (m : Measurable x)
    (unit : ∀ᵐ ω ∂μ, ‖x ω‖ = 1) : ∀ᵐ v ∂μ.map x, ‖v‖ = 1 :=
  (ae_map_iff m.aemeasurable (measurableSet_eq_fun measurable_id.norm measurable_const)).mpr unit

namespace Tape

variable {D U : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
  [MeasurableSpace (X →L[ℝ] X)] [BorelSpace (X →L[ℝ] ℝ)]
  {d : D → U} {P : U → X →L[ℝ] X}
  {x : (ℤ → D) → X} {f : (ℤ → D) → Covec X} {M N : ℝ}

theorem NaturalPair.forward_regular (h : NaturalPair ν d P x f)
    (a : Regular (Law ν) x M) (b : Regular (Law ν) f N) :
    Marginals (Law ν) x f M where
  avoids v nv := b.avoids (evaluation v) (norm_ne_zero_iff.mp
    (by rw [evaluation_norm]; exact norm_ne_zero_iff.mpr nv))
  bound := (image_unit h.left.dual h.unit).mono fun g hg => a.bound g hg

variable [BorelSpace X] [BorelSpace (X →L[ℝ] X)]
  [MeasurableSpace (Covec X →L[ℝ] Covec X)] [BorelSpace (Covec X →L[ℝ] Covec X)]
  [MeasurableSpace (Covec X →L[ℝ] ℝ)] [BorelSpace (Covec X →L[ℝ] ℝ)]

omit [BorelSpace (X →L[ℝ] ℝ)] in
theorem NaturalPair.backward_regular (h : NaturalPair ν d P x f)
    (a : Regular (Law ν) x M) (b : Regular (Law ν) f N) :
    Marginals (Law ν) (backLine f) (backDual x) N := by
  have mx := h.past_line.mono (Tape.forward ν).le le_rfl
  constructor
  · intro g ng
    have cont : Continuous (fun e : Covec (Covec X) => e g) :=
      continuous_id.clm_apply continuous_const
    have m : MeasurableSet {e : Covec (Covec X) | e g ≠ 0} :=
      (isOpen_ne_fun cont continuous_const).measurableSet
    exact (ae_map_iff h.right.dual.aemeasurable m).mpr
      ((shift_law ν).quasiMeasurePreserving.ae (ae_of_ae_map mx.aemeasurable (a.avoids g ng)))
  · have eq : (Law ν).map (backLine f) = (Law ν).map f := by
      rw [backLine,← Measure.map_map h.left.dual shift.measurable,(shift_law ν).map_eq]
    rw [eq]
    exact (image_unit h.right.dual h.right.unit).mono fun g hg => b.bound g hg

omit [MeasurableSpace (Covec X →L[ℝ] Covec X)] [BorelSpace (Covec X →L[ℝ] Covec X)]
  [MeasurableSpace (Covec X →L[ℝ] ℝ)] [BorelSpace (Covec X →L[ℝ] ℝ)] in
theorem NaturalPair.angle [FiniteDimensional ℝ X] (h : NaturalPair ν d P x f)
    (a : Regular (Law ν) x M) (b : Regular (Law ν) f N) :
    (∀ᵐ ω ∂Law ν, 0 < |f ω (x ω)|) ∧
    MemLp (fun ω => Real.log |f ω (x ω)|) 2 (Law ν) := by
  have l := (h.left.stationary (Tape.forward ν)).lines
  have reg := h.forward_regular a b
  exact ⟨l.initial_pos (image_unit (h.past_line.mono (Tape.forward ν).le le_rfl) h.norm)
    reg.avoids,l.log_pair reg.bound⟩

end Tape
end FlagRecovery.Barrier.Passage.Sharp
end
