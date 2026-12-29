import SharpOrigin

/-!
## The forward line and the future covector

The reversed process starts from f at time one, and has covector given
by evaluation at x at time one. This offset makes its innovation the
transpose of exactly the time-zero matrix.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp.Tape

variable {D U X : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def now (d : D → U) (ω : ℤ → D) := d (ω 0)

def backLine (f : (ℤ → D) → Covec X) := f ∘ shift

def evaluation (x : X) : Covec (Covec X) := NormedSpace.inclusionInDoubleDual ℝ X x

def backDual (x : (ℤ → D) → X) := evaluation ∘ x ∘ shift

theorem evaluation_norm (x : X) : ‖evaluation x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map x

theorem evaluation_apply (x : X) (f : Covec X) : evaluation x f = f x := rfl

theorem field_shift :
    (field (D := D) {i | 0 ≤ i}).comap shift = future.sets := by
  rw [show (⇑(shift (D := D))) = (fun x i => x (i+1)) from rfl,field_comap,future]
  congr 1
  ext i
  simp only [Set.mem_image,Set.mem_setOf_eq]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · intro h; exact ⟨i-1,by omega,by omega⟩

variable [MeasurableSpace X] [MeasurableSpace (X →L[ℝ] X)]
  [MeasurableSpace (X →L[ℝ] ℝ)] {d : D → U} {P : U → X →L[ℝ] X}
  {x : (ℤ → D) → X} {f : (ℤ → D) → Covec X}

structure NaturalPair (ν : Measure D) [IsProbabilityMeasure ν]
    (d : D → U) (P : U → X →L[ℝ] X) (x : (ℤ → D) → X) (f : (ℤ → D) → Covec X) : Prop where
  step : Measurable (P ∘ d)
  past_line : Measurable[past.sets] x
  future_dual : Measurable[field {i | 0 ≤ i}] f
  unit : ∀ᵐ ω ∂Law ν, ‖f ω‖ = 1
  norm : ∀ᵐ ω ∂Law ν, ‖x ω‖ = 1
  forward : ∀ᵐ ω ∂Law ν, ∃ c : ℝ, c ≠ 0 ∧ P (now d ω) (x ω) = c • x (shift ω)
  backward : ∀ᵐ ω ∂Law ν, ∃ c : ℝ, c ≠ 0 ∧
    (f (shift ω)).comp (P (now d ω)) = c • f ω

theorem NaturalPair.left (h : NaturalPair ν d P x f) : Origin (Law ν) shift past (now d) P x f where
  step := by
    rw [next]
    exact h.step.comp (coord (show 0 ∈ {i : ℤ | i ≤ 0} from le_refl (0:ℤ)))
  line := h.past_line
  dual := h.future_dual.mono (field_le _) le_rfl
  future := indep_of_indep_of_le_right (field_indep ν
    (show Disjoint {i : ℤ | i < 0} {i | 0 ≤ i} by
      simp only [Set.disjoint_left,Set.mem_setOf_eq]; omega)) h.future_dual.comap_le
  unit := h.unit
  norm := h.norm
  forward := h.forward
  backward := h.backward

variable [BorelSpace X] [BorelSpace (X →L[ℝ] X)]
    [MeasurableSpace (Covec X →L[ℝ] Covec X)] [BorelSpace (Covec X →L[ℝ] Covec X)]
    [MeasurableSpace (Covec X →L[ℝ] ℝ)] [BorelSpace (Covec X →L[ℝ] ℝ)]

theorem NaturalPair.right (h : NaturalPair ν d P x f) :
    Origin (Law ν) shift.symm future (now d) (transpose ∘ P) (backLine f) (backDual x) := by
  have mx : Measurable[field {i | i ≤ 0}] (backDual x) := by
    rw [← next]
    exact (NormedSpace.inclusionInDoubleDual ℝ X).continuous.measurable.comp
      (h.past_line.comp (comap_measurable _))
  refine ⟨?_,?_,mx.mono (field_le _) le_rfl,?_,?_,?_,?_,?_⟩
  · rw [prev]
    exact continuous_transpose.measurable.comp (h.step.comp (coord
      (show 0 ∈ {i : ℤ | 0 ≤ i} from le_refl (0:ℤ))))
  · rw [← field_shift]
    exact h.future_dual.comp (comap_measurable _)
  · exact indep_of_indep_of_le_right (field_indep ν
      (show Disjoint {i : ℤ | 0 < i} {i | i ≤ 0} by
        simp only [Set.disjoint_left,Set.mem_setOf_eq]; omega)) mx.comap_le
  · filter_upwards [(shift_law ν).quasiMeasurePreserving.ae h.norm] with ω e
    exact (evaluation_norm _).trans e
  · exact (shift_law ν).quasiMeasurePreserving.ae h.unit
  · filter_upwards [h.backward] with ω hω
    obtain ⟨c,nz,e⟩ := hω
    refine ⟨c,nz,?_⟩
    simp only [backLine,Function.comp_apply,MeasurableEquiv.apply_symm_apply]
    exact e
  · filter_upwards [h.forward] with ω hω
    obtain ⟨c,nz,e⟩ := hω
    refine ⟨c,nz,?_⟩
    ext g
    simp only [backDual,Function.comp_apply,MeasurableEquiv.apply_symm_apply,
      ContinuousLinearMap.comp_apply,evaluation_apply,transpose_apply,e,map_smul,
      ContinuousLinearMap.smul_apply]

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
