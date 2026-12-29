import SharpFull

/-!
## Restriction to the actual support

Working over the support alphabet avoids any extension problem for a
finite quotient on a disconnected support inside a connected space. The
factor to the given original law is measure preserving.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I : Type*} [MeasurableSpace I] [TopologicalSpace I]
  (p : Measure I)

def onSupport : Measure p.support := p.comap Subtype.val

variable [BorelSpace I] [SecondCountableTopology I]

theorem support_law : MeasurePreserving Subtype.val (onSupport p) p :=
  ⟨measurable_subtype_coe,by
    rw [onSupport,map_comap_subtype_coe p.isClosed_support.measurableSet,
      Measure.restrict_eq_self_of_ae_mem (s := p.support) p.support_mem_ae]⟩

theorem support_full : (onSupport p).support = Set.univ := by
  refine Set.eq_univ_of_forall fun x => (Measure.mem_support_iff_forall _).mpr ?_
  intro V hV
  rw [nhds_subtype_eq_comap,Filter.mem_comap] at hV
  obtain ⟨U,hU,sub⟩ := hV
  have pos := (Measure.mem_support_iff_forall _).mp x.property U hU
  have e := MeasurableEmbedding.subtype_coe p.isClosed_support.measurableSet
  have eq : onSupport p (Subtype.val ⁻¹' U) = p U := by
    rw [← e.map_apply,(support_law p).map_eq]
  exact pos.trans_le (eq.ge.trans (measure_mono sub))

variable [IsProbabilityMeasure p]

instance support_probability : IsProbabilityMeasure (onSupport p) where
  measure_univ := by
    have eq := (support_law p).measure_preimage MeasurableSet.univ.nullMeasurableSet
    simpa only [Set.preimage_univ,measure_univ] using eq

def forgetSupport (x : ℕ → p.support) (n : ℕ) : I := (x n).val

theorem forget_law : MeasurePreserving (forgetSupport p) (iid (onSupport p)) (iid p) := by
  have h := Tape.observe (onSupport p) (J := ℕ) (support_law p).measurable
  rw [(support_law p).map_eq] at h
  exact h

omit [BorelSpace I] [SecondCountableTopology I] [IsProbabilityMeasure p] in
theorem forget_prefix (x : ℕ → p.support) (n : ℕ) :
    (readWord x n).map Subtype.val = readWord (forgetSupport p x) n := by
  simp [readWord,forgetSupport,List.map_ofFn,Function.comp_def]

omit [BorelSpace I] [SecondCountableTopology I] [IsProbabilityMeasure p] in
theorem lift_word (u : List I) (hu : ∀ i ∈ u, i ∈ p.support) :
    ∃ v : List p.support, v.map Subtype.val = u := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons i u ih =>
    obtain ⟨v,rfl⟩ := ih fun j hj => hu j (List.mem_cons_of_mem i hj)
    exact ⟨⟨i,hu i List.mem_cons_self⟩ :: v,rfl⟩

end FlagRecovery.Barrier.Passage.Sharp
end
