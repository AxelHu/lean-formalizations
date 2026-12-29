import SharpSupport

/-!
## Returning the full-support conclusions to the user law

Both strict witnesses and the zero case are support statements. There
is no use of a positive atom at the witnessing word.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I J K : Type*} [MeasurableSpace I] [TopologicalSpace I]
  {p : Measure I} {m : I → ℝ}
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
  {T : ∀ j, I → V j →L[ℝ] V j} {a : K → J → ℝ} {L : J → ℝ} {κ : ℝ}

def restricted (p : Measure I) (T : ∀ j, I → V j →L[ℝ] V j) (j : J) :=
  T j ∘ (Subtype.val : p.support → I)

variable [BorelSpace I] [SecondCountableTopology I]

theorem Second.restrict (s : Second p T m) :
    Second (onSupport p) (restricted p T) (m ∘ Subtype.val) where
  measurable := s.measurable.comp measurable_subtype_coe
  square := (support_law p).integrable_comp_of_integrable s.square
  nonneg i := s.nonneg i.val
  inj j i := s.inj j i.val
  up j i := s.up j i.val
  inv j i := s.inv j i.val

variable [Fintype J] [IsProbabilityMeasure p]

theorem AtZero.restrict (zero : AtZero p T a L) : AtZero (onSupport p) (restricted p T) a L where
  positive := zero.positive
  active := zero.active
  critical := zero.critical
  growth j := by
    filter_upwards [(forget_law p).quasiMeasurePreserving.ae (zero.growth j)] with x hx
    simpa only [restricted,logOp,prod_map,forget_prefix] using hx

variable [Fintype K] [Nonempty K]

omit [BorelSpace I] [SecondCountableTopology I] [IsProbabilityMeasure p] in
theorem restricted_cost (u : List p.support) :
    binaryCost (restricted p T) a u = binaryCost T a (u.map Subtype.val) := by
  simp only [restricted,binaryCost,jointCost,logOp,prod_map]

omit [IsProbabilityMeasure p] in
theorem strict_restricted : Strict (onSupport p) (binaryCost (restricted p T) a) ↔
    Strict p (binaryCost T a) := by
  constructor
  · rintro ⟨v,ne,_,neg⟩
    refine ⟨v.map Subtype.val,by simpa only [← List.length_pos_iff,List.length_map] using ne,?_,by rwa [← restricted_cost]⟩
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.property
  · rintro ⟨u,ne,supp,neg⟩
    obtain ⟨v,rfl⟩ := lift_word p u supp
    exact ⟨v,by simpa only [← List.length_pos_iff,List.length_map] using ne,fun _ _ => by rw [support_full]; trivial,
      by rwa [restricted_cost]⟩

theorem Simultaneous.extend [∀ j, Nontrivial (V j)] (h : Simultaneous (onSupport p) (restricted p T) a κ)
    (hp : ∀ j, Continuous (T j)) (inj : ∀ j i, Function.Injective (T j i)) :
    Simultaneous p T a κ where
  nonneg := h.nonneg
  positive := h.positive.trans strict_restricted
  vanishing z u hu := by
    obtain ⟨v,rfl⟩ := lift_word p u hu
    rw [← restricted_cost]
    exact h.vanishing z v fun _ _ => by rw [support_full]; trivial
  exact_value := by
    rw [← (forget_law p).map_eq]
    apply (ae_map_iff (forget_law p).measurable.aemeasurable ?_).mpr
    · filter_upwards [h.exact_value] with x hx
      simpa only [restricted_cost,forget_prefix] using hx
    · apply measurableSet_eq_fun _ measurable_const
      apply Measurable.liminf
      intro n
      exact (((continuous_cost hp inj a n).measurable.div_const _).div_const _).coe_real_ereal

end FlagRecovery.Barrier.Passage.Sharp
end
