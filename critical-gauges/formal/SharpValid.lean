import SharpPrepared
import SharpStitch

/-!
## Actual evaluations, including the exceptional paths

The readout has a fixed fallback on paths that never return or that
use a letter outside the support. This is a measurable event. Hence
adapted representatives can be chosen without completing any past
sigma algebra or changing any positive word.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
namespace FlagRecovery.Barrier.Passage.Sharp
open Address

variable {I G V : Type*} [Group G] [MeasurableSpace I] [TopologicalSpace I]
  [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]
  {p : Measure I} {q : I → G} {m : I → ℝ}

def valid (p : Measure I) (q : I → G) :=
  {x : ℕ → I | ∃ y : Loop p q, y.val = readWord x (firstReturn q x)}

theorem valid_measurable (p : Measure I) (hq : Continuous q) : MeasurableSet (valid p q) := by
  have eq : valid p q = ⋃ n : ℕ, slice q n ∩
      ⋂ i : Fin (n+1), {x : ℕ → I | x i ∈ p.support} := by
    ext x
    simp only [valid,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff,slice,Set.mem_iInter]
    constructor
    · rintro ⟨u,e⟩
      have ne := u.property.1
      rw [e,← List.length_pos_iff,read_length] at ne
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ne.ne'
      refine ⟨n,hn,fun i => u.property.2.1 _ ?_⟩
      rw [e,hn,readWord]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · rintro ⟨n,hn,h⟩
      have pos : 0 < firstReturn q x := by omega
      refine ⟨⟨_,List.length_pos_iff.mp (by rwa [read_length]),?_,(first_hit pos).2⟩,rfl⟩
      intro i hi
      rw [hn,readWord] at hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact h j
  rw [eq]
  exact MeasurableSet.iUnion fun n => (return_past hq n).measurable.inter
    (MeasurableSet.iInter fun i => (measurable_pi_apply (i : ℕ)) p.isClosed_support.measurableSet)

variable [Finite G] [IsProbabilityMeasure p]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
  {T : Loop p q → V →L[ℝ] V}

theorem Trace.matrix_measurable (h : Trace T) (hq : Continuous q) :
    Measurable (T ∘ readLoop p hq) := by
  classical
  let R := (loop_ae hq p).exists.choose_spec.choose
  have eq : T ∘ readLoop p hq = (fun u => if u ∈ valid p q then h.signal u else T R) := by
    funext u
    by_cases hv : u ∈ valid p q
    · rw [if_pos hv,Function.comp_apply,readLoop]
      change ∃ y : Loop p q, y.val = readWord u (firstReturn q u) at hv
      rw [dif_pos hv]
      exact (h.on_word _ _ _ hv.choose_spec.symm).symm
    · rw [if_neg hv,Function.comp_apply,readLoop]
      change ¬∃ y : Loop p q, y.val = readWord u (firstReturn q u) at hv
      rw [dif_neg hv]
  rw [eq]
  exact Measurable.ite (valid_measurable p hq) (h.reading hq).measurable measurable_const

theorem Trace.ready (h : Trace T) (hq : Continuous q)
    (hm : Measurable m) (sq : Integrable (fun i => m i ^ 2) p)
    (ctrl : Controlled m T) (strong : Strong T) : Prepared hq T (T ∘ readLoop p hq) := by
  have a := h.prepare hq hm sq ctrl strong
  have eq : (iid p).map (T ∘ readLoop p hq) = (iid p).map h.signal :=
    Measure.map_congr (a.actual.mono fun _ e => e.symm)
  refine ⟨⟨h.matrix_measurable hq,?_⟩,Eventually.of_forall fun _ => rfl,?_,a.primitive,
    a.invertible,?_,a.generated,?_⟩
  · intro u v pos fixed
    exact congrArg T (Tape.read_same p hq pos fixed)
  · obtain ⟨b,mb,ib,ae⟩ := a.moments
    refine ⟨b,mb,ib,?_⟩
    filter_upwards [ae,a.actual] with u hu e
    rw [Function.comp_apply,← e]
    exact hu
  · rw [eq]; exact a.visible
  · rw [eq]; exact a.strong

end FlagRecovery.Barrier.Passage.Sharp
end
