import SharpPrepared

/-! Reading a positive-sign excursion into a general space, with
continuity on every length slice. The sign step is a finite quotient. -/
noncomputable section
open MeasureTheory Filter Topology
open FlagRecovery.Barrier.Passage FlagRecovery.Barrier.Passage.Sharp
open FlagRecovery.Barrier.Address
namespace Critical.Returns

variable {I G D : Type*} [TopologicalSpace I] [MeasurableSpace I]
  [Group G] {p : Measure I} {q : I → G} [TopologicalSpace D]
  {r : List I → D}

def emit (q : I → G) (r : List I → D) (x : ℕ → I) :=
  r (readWord x (firstReturn q x))

variable [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] [Finite G]
  (ct : ∀ n, Continuous fun x => r (readWord x n)) (hq : Continuous q)
include ct hq
omit [MeasurableSpace I] [Finite G] in
theorem emit_cont {u : ℕ → I}
    (pos : 0 < firstReturn q u) : ContinuousAt (emit q r) u := by
  have op : IsOpen {x | firstReturn q x = firstReturn q u} := by
    obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [eq,first_slice]
    exact (survive_open hq _).inter
      ((isOpen_discrete ({1} : Set G)).preimage (continuous_state hq _))
  apply (ct (firstReturn q u)).continuousAt.congr
  filter_upwards [op.mem_nhds (show u ∈ _ from rfl)] with x hx
  change firstReturn q x = firstReturn q u at hx
  rw [emit,hx]

variable [SecondCountableTopology I] [BorelSpace I]
  [MeasurableSpace D] [BorelSpace D]

omit [Finite G] in
theorem observation :
    Reading q (emit q r) := by
  constructor
  · let g : (ℕ → I) × ℕ → D := fun x => r (readWord x.1 x.2)
    have mg : Measurable g :=
      measurable_from_prod_countable_left fun n => (ct n).measurable
    exact mg.comp (measurable_id.prodMk (measurable_return hq))
  · intro u v pos eq
    have same : firstReturn q u = firstReturn q v := by
      obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [e] at eq ⊢
      exact ((return_past hq n).fixed u v eq).mp e |>.symm
    rw [emit,emit,← same,read_fixed eq]

variable [IsProbabilityMeasure p]

omit [Finite G] in
theorem visible (u : Loop p q)
    (primitive : Primitive u) : r u.val ∈ ((iid p).map (emit q r)).support := by
  obtain ⟨x,hx,word⟩ := extend_word u.property.1 u.property.2.1
  have time := primitive_after primitive word
  have pos : 0 < firstReturn q x := time.symm ▸ List.length_pos_iff.mpr u.property.1
  have val : (emit q r) x = r u.val := by rw [emit,time,word]
  rw [← val,Measure.mem_support_iff_forall]
  intro U mem
  have pre := emit_cont ct hq pos (interior_mem_nhds.mpr mem)
  have good := (Measure.mem_support_iff_forall _).mp hx ((emit q r) ⁻¹' interior U) pre
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset (s := U)))
  rw [Measure.map_apply (observation ct hq).measurable isOpen_interior.measurableSet]
  exact good

end Critical.Returns
