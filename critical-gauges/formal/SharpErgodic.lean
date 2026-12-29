import SharpTape
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
## Ergodicity of the shift

A measurable invariant event is approximated in measure by a finite
coordinate event. A sufficiently long translate of the latter is independent
of it. No standard-Borel assumption on the individual alphabet is needed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal symmDiff
namespace FlagRecovery.Barrier.Passage.Sharp.Tape

variable {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]

def windows (D : Type*) [MeasurableSpace D] : Set (Set (ℤ → D)) :=
  {B | ∃ s : Finset ℤ, MeasurableSet[field (s : Set ℤ)] B}

theorem window_ring : IsSetRing (windows D) where
  empty_mem := ⟨∅, by letI := field (D := D) ((∅ : Finset ℤ) : Set ℤ); exact MeasurableSet.empty⟩
  union_mem := by
    rintro A B ⟨s,ms⟩ ⟨t,mt⟩
    refine ⟨s ∪ t, ?_⟩
    rw [coe_union]
    exact (field_mono Set.subset_union_left _ ms).union (field_mono Set.subset_union_right _ mt)
  diff_mem := by
    rintro A B ⟨s,ms⟩ ⟨t,mt⟩
    refine ⟨s ∪ t, ?_⟩
    rw [coe_union]
    exact (field_mono Set.subset_union_left _ ms).diff (field_mono Set.subset_union_right _ mt)

theorem window_generate :
    (inferInstance : MeasurableSpace (ℤ → D)) = MeasurableSpace.generateFrom (windows D) := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    intro A mA
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨{i},(coord (show i ∈ (({i} : Finset ℤ) : Set ℤ) from by simp)).comap_le A mA⟩
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨s,h⟩
    exact field_le _ _ h

theorem approximate {A : Set (ℤ → D)} (mA : MeasurableSet A) {ε : ℝ} (pos : 0 < ε) :
    ∃ B ∈ windows D, (Law ν).real (B ∆ A) < ε := by
  have cover : ∃ C : Set (Set (ℤ → D)), C.Countable ∧ C ⊆ windows D ∧ (Law ν) (⋃₀ C)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr ⟨∅,MeasurableSet.univ⟩,
      by simp⟩
  obtain ⟨B,hB,err⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    window_ring cover window_generate mA (ENNReal.ofReal_pos.mpr pos)
  exact ⟨B,hB,by simpa [measureReal_def,ENNReal.toReal_ofReal pos.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr err⟩

theorem far {B : Set (ℤ → D)} (h : B ∈ windows D) :
    ∃ n : ℕ, IndepSet B ((shift^[n]) ⁻¹' Bᶜ) (Law ν) := by
  obtain ⟨s,ms⟩ := h
  let n := 2 * s.sup Int.natAbs + 1
  have disj : Disjoint (s : Set ℤ) ((fun i : ℤ => i + n) '' (s : Set ℤ)) := by
    rw [Set.disjoint_left]
    rintro i hi ⟨j,hj,rfl⟩
    have h₁ := Finset.le_sup (s := s) (f := Int.natAbs) hi
    have h₂ := Finset.le_sup (s := s) (f := Int.natAbs) hj
    dsimp [n] at *
    omega
  refine ⟨n,(field_indep ν disj).indepSet_of_measurableSet ms ?_⟩
  rw [← field_comap,show (⇑(shift (D := D)))^[n] = (fun x i => x (i+n)) from
    funext fun x => funext fun i => shift_iter x n i]
  exact ⟨Bᶜ, ms.compl,rfl⟩

theorem ergodic : Ergodic shift (Law ν) := by
  let μ := Law ν
  refine ⟨shift_law ν,⟨?_⟩⟩
  intro A mA inv
  rw [eventuallyConst_set']
  suffices h : μ A = 0 ∨ μ Aᶜ = 0 by simpa using h
  by_contra! both
  have a : 0 < μ.real A := ENNReal.toReal_pos both.1 (measure_ne_top _ _)
  have b : 0 < μ.real Aᶜ := ENNReal.toReal_pos both.2 (measure_ne_top _ _)
  let ε := min (min (μ.real A / 2) (μ.real Aᶜ / 2)) (μ.real A * μ.real Aᶜ / 8)
  obtain ⟨B,hB,err⟩ := approximate ν mA (show 0 < ε by unfold ε; positivity)
  obtain ⟨n,ind⟩ := far ν hB
  obtain ⟨s,ms⟩ := hB
  have mB : MeasurableSet B := field_le _ _ ms
  let E := B ∆ A
  have mE : MeasurableSet E := mB.symmDiff mA
  change μ.real E < min (min _ _) _ at err
  rw [lt_min_iff,lt_min_iff] at err
  have sm (X Y : Set (ℤ → D)) (h : X ⊆ Y ∪ E) : μ.real X ≤ μ.real Y + μ.real E :=
    (measureReal_mono h).trans (measureReal_union_le _ _)
  have ma : μ.real A / 2 ≤ μ.real B := by
    linarith [sm A B (by unfold E; simp only [symmDiff_def,Set.sup_eq_union]; grind),err.1.1]
  have mb : μ.real Aᶜ / 2 ≤ μ.real Bᶜ := by
    linarith [sm Aᶜ Bᶜ (by unfold E; simp only [symmDiff_def,Set.sup_eq_union]; grind),err.1.2]
  let f := (⇑(shift (D := D)))^[n]
  have mf : MeasurePreserving f μ μ := (shift_law ν).iterate n
  have same (Y : Set (ℤ → D)) (h : MeasurableSet Y) : μ.real (f ⁻¹' Y) = μ.real Y :=
    congrArg ENNReal.toReal (mf.measure_preimage h.nullMeasurableSet)
  have ie : f ⁻¹' A = A := Function.IsFixedPt.preimage_iterate inv n
  have sub : B ∩ f ⁻¹' Bᶜ ⊆ f ⁻¹' E ∪ E := by
    unfold E
    simp only [symmDiff_def,Set.sup_eq_union,Set.preimage_union,Set.preimage_diff,ie,Set.preimage_compl]
    grind
  have upper := sm _ _ sub
  rw [same _ mE,measureReal_def,ind.measure_inter_eq_mul,ENNReal.toReal_mul] at upper
  change μ.real B * μ.real (f ⁻¹' Bᶜ) ≤ _ at upper
  rw [same _ mB.compl] at upper
  have low := mul_le_mul ma mb (by positivity) (by positivity)
  linarith [err.2]

theorem forward : PastAction (Law ν) shift past :=
  ⟨ergodic ν,field_le _,by rw [next]; exact field_mono (by simp only [Set.subset_def,Set.mem_setOf_eq]; exact fun _ hi => le_of_lt hi)⟩

theorem backward : PastAction (Law ν) shift.symm future :=
  ⟨(ergodic ν).symm,field_le _,by rw [prev]; exact field_mono (by simp only [Set.subset_def,Set.mem_setOf_eq]; exact fun _ hi => le_of_lt hi)⟩

end FlagRecovery.Barrier.Passage.Sharp.Tape
end
