import NearbyCoding

/-! The actual stationary measure, its exact support and the
verified bridge to the external projection theorem. -/

noncomputable section
open Set Metric Real Filter Topology
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre

variable {z : Params}

open Tree MeasureTheory Critical.Fine FlagRecovery.Barrier.Address
variable {p : ℝ}

def source (h : Small z) (a : Range p) := (binary p a.1 a.lt).map h.read

instance probability (h : Small z) (a : Range p) : IsProbabilityMeasure (source h a) := by
  unfold source binary
  exact Measure.isProbabilityMeasure_map h.read_cont.measurable.aemeasurable

theorem source_full (h : Small z) (a : Range p) : ∀ᵐ x ∂source h a, x ∈ h.limitSet := by
  apply (ae_map_iff (p := fun x => x ∈ h.limitSet) h.read_cont.measurable.aemeasurable
    h.compact.isClosed.measurableSet).mpr
  exact ae_of_all _ fun x => ⟨x,rfl⟩

def event (z : Params) (μ : Measure Point) (S : Set Point) (w : Path) :=
  μ.real (act z w ⁻¹' S)

theorem event_split (h : Small z) (a : Range p) {S : Set Point} (hs : MeasurableSet S)
    (w : Path) :
    event z (source h a) S w = (1-p) * event z (source h a) S (w++[false]) +
      p * event z (source h a) S (w++[true]) := by
  let coinLaw := coin ⟨p,a.1.le⟩ (show (⟨p,a.1.le⟩ : NNReal) ≤ 1 from a.lt.le)
  have cont (i : Bool) : Measurable (act z [i]) := (act_continuous _ _).measurable
  have e := invariant coinLaw h.read (fun i => act z [i]) h.read_cont.measurable cont
    h.prepend _ ((act_continuous z w).measurable hs)
  unfold coinLaw at e
  rw [Fintype.sum_bool,add_comm,coin_left,coin_right] at e
  have app (u : Path) : act z (w ++ u) = act z w ∘ act z u := funext (act_app _ _ _)
  rw [event,event,event,app,app]
  exact e

theorem event_one (h : Small z) (a : Range p) {S : Set Point} {w : Path}
    (all : ∀ x ∈ h.limitSet, act z w x ∈ S) : event z (source h a) S w = 1 := by
  refine le_antisymm measureReal_le_one ?_
  rw [← probReal_univ (μ := source h a)]
  exact real_mono ((source_full h a).mono fun x hx _ => all x hx)

theorem event_empty (h : Small z) (a : Range p) {S : Set Point} {w : Path}
    (none : ∀ x ∈ h.limitSet, act z w x ∉ S) : event z (source h a) S w = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  rw [← measureReal_empty (μ := source h a)]
  exact real_mono ((source_full h a).mono fun x hx b => (none x hx b).elim)

theorem event_positive (h : Small z) (a : Range p) {S : Set Point} (hs : MeasurableSet S)
    (v : Path) (hv : 0 < event z (source h a) S v) : 0 < source h a S := by
  induction v using List.reverseRecOn with
  | nil =>
    change 0 < (source h a).real S at hv
    exact pos_of_ne_zero fun e => by simp [Measure.real_def,e] at hv
  | append_singleton w i ih =>
    apply ih
    rw [event_split h a hs]
    cases i
    · exact add_pos_of_pos_of_nonneg (mul_pos a.left hv) (mul_nonneg a.1.le measureReal_nonneg)
    exact add_pos_of_nonneg_of_pos (mul_nonneg a.left.le measureReal_nonneg) (mul_pos a.1 hv)

theorem charges (h : Small z) (a : Range p) {U : Set Point} (op : IsOpen U)
    {x : Point} (hx : x ∈ h.limitSet) (u : x ∈ U) : 0 < source h a U := by
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨ε,ep,b⟩ := Metric.isOpen_iff.mp op _ u
  obtain ⟨n,sz⟩ := exists_pow_lt_of_lt_one (show 0 < ε/6 by positivity)
    (show (61:ℝ)/100 < 1 by norm_num)
  obtain ⟨y,hy,e⟩ := h.part_mem t n
  apply event_positive h a op.measurableSet (part t n)
  rw [event_one h a]
  · norm_num
  intro x hx
  apply b
  rw [mem_ball,← e]
  have d : dist x y ≤ 6 := by
    linarith only [mem_closedBall.mp (h.sub hx).1.1,mem_closedBall.mp hy.1.1,
      dist_triangle x 0 y,dist_comm (0:Point) y]
  have l := h.dist_word (part t n) x y
  rw [part_length] at l
  exact l.trans_lt ((mul_le_mul_of_nonneg_left d (by positivity)).trans_lt
    (by linarith only [sz]))

theorem exact_support (h : Small z) (a : Range p) {g : Point → ℝ} (c : Continuous g) :
    ((source h a).map g).support = g '' h.limitSet := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed (h.compact.image c).isClosed
    change (source h a).map g (g '' h.limitSet)ᶜ = 0
    rw [Measure.map_apply c.measurable (h.compact.image c).isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (fun x hx hk => hx ⟨x,hk,rfl⟩) (ae_iff.mp (source_full h a))
  rw [Measure.support_eq_forall_isOpen]
  rintro _ ⟨x,hx,rfl⟩ U mem op
  rw [Measure.map_apply c.measurable op.measurableSet]
  exact charges h a (op.preimage c) hx mem

theorem verified (h : Small z) (a : Balance z p) :
    Inputs (system z) (shift z) h.read p a.1.1 a.1.lt :=
  ⟨h.bijective,h.euclidean,h.addresses,h.exponential,h.regular,(h.critical_iff a.1).mpr a⟩

theorem projections (external : ExternalAtCriticality) (h : Small z) (a : Balance z p) :
    LinearInput (source h a.1) :=
  external _ _ _ _ _ _ (verified h a)

end Critical.Cantor.Near
end
