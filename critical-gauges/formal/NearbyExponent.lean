import NearbyPhysical

/-! Restore the actual random products. The comparison costs one
fixed condition number, with no dependence on word length. -/

noncomputable section
open MeasureTheory Set Metric Real Filter Topology
open scoped ContDiff ENNReal NNReal
namespace Critical.Cantor.Near
open Walk Jets Projection Quad Fibre Tree Critical.Fine

variable {z : Params}

variable {P : Set Params} {r : Raw} {p : ℝ}

theorem Admissible.product (a : Admissible P r) (w : Path) (x : Point) :
    Projection.product r.1 w (frame r x) = frame r (lin (normalized r) w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Projection.product,ContinuousLinearMap.comp_apply,ih,a.linear,lin_cons]

theorem norm_conjugation (A B F G : End) (e : ∀ x, A x = F (B (G x))) :
    ‖A‖ ≤ (‖F‖*‖G‖) * ‖B‖ := by
  have q : A = F.comp (B.comp G) := by ext x : 1; exact e x
  rw [q]
  exact (F.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (B.opNorm_comp_le G)
    (norm_nonneg _)).trans_eq (by ring))

theorem Admissible.compare (a : Admissible P r) (w : Path) :
    let L := ‖frame r‖ * ‖(frame r).inverse‖
    ‖Projection.product r.1 w‖ ≤ L * ‖lin (normalized r) w‖ ∧
      ‖lin (normalized r) w‖ ≤ L * ‖Projection.product r.1 w‖ := by
  constructor
  · apply norm_conjugation
    intro x
    rw [← a.product,a.regular.self_apply_inverse]
  rw [mul_comm ‖frame r‖]
  apply norm_conjugation
  intro x
  rw [a.product,a.regular.inverse_apply_self]

def condition (r : Raw) := ‖frame r‖ * ‖(frame r).inverse‖

theorem Admissible.logs (a : Admissible P r) (k : Small (normalized r)) (w : Path) :
    log ‖lin (normalized r) w‖ - log (condition r) ≤ log ‖Projection.product r.1 w‖ ∧
    log ‖Projection.product r.1 w‖ ≤ log ‖lin (normalized r) w‖ + log (condition r) := by
  obtain ⟨u,d⟩ := a.compare w
  have b := (k.span_pos w).trans_le (k.operator w).1
  have pc : 0 < condition r := pos_of_mul_pos_left (b.trans_le d) (norm_nonneg _)
  have p := pos_of_mul_pos_right (b.trans_le d) pc.le
  change ‖Projection.product r.1 w‖ ≤ condition r * ‖lin (normalized r) w‖ at u
  change ‖lin (normalized r) w‖ ≤ condition r * ‖Projection.product r.1 w‖ at d
  have l := log_le_log b d
  have t := log_le_log p u
  rw [log_mul pc.ne' p.ne'] at l
  rw [log_mul pc.ne' b.ne'] at t
  constructor <;> linarith only [l,t]

theorem Admissible.lyapunov (a : Admissible P r) (k : Small (normalized r)) (hp : Range p) :
    ∀ᵐ x ∂binary p hp.1 hp.lt, Tendsto
      (fun n : ℕ => log ‖Projection.product r.1 (part x n)‖ / n)
      atTop (𝓝 (exponent (normalized r) p)) := by
  filter_upwards [k.lyapunov hp] with x hx
  have t : Tendsto (fun n : ℕ => log (condition r) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have low := hx.sub t
  have high := hx.add t
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le low high
  · intro n
    simpa only [sub_div] using div_le_div_of_nonneg_right (a.logs k (part x n)).1 (Nat.cast_nonneg n)
  intro n
  simpa only [add_div] using div_le_div_of_nonneg_right (a.logs k (part x n)).2 (Nat.cast_nonneg n)

theorem Admissible.balance_iff (a : Admissible P r) (k : Small (normalized r)) (hp : Range p) :
    CriticalEntropy r.1 p hp.1 hp.lt ↔ Balance (normalized r) p := by
  constructor
  · intro b
    haveI : IsProbabilityMeasure (binary p hp.1 hp.lt) := by unfold binary; infer_instance
    obtain ⟨_,l,t⟩ := (Filter.Eventually.and (a.lyapunov k hp) b).exists
    exact ⟨hp,tendsto_nhds_unique l t⟩
  intro b
  have t := a.lyapunov k hp
  rw [b.2] at t
  exact t

def AtEntropy (r : Raw) (p : ℝ) :=
  ∃ hp : Range p, CriticalEntropy r.1 p hp.1 hp.lt

theorem Admissible.unique (a : Admissible P r) (k : Small (normalized r))
    (b : Balance (normalized r) p) (q : ℝ) : AtEntropy r q ↔ q = p := by
  constructor
  · rintro ⟨hp,e⟩
    exact k.unique ((a.balance_iff k hp).mp e) b
  rintro rfl
  exact ⟨b.1,(a.balance_iff k b.1).mpr b⟩

def physicalMeasure (k : Small (normalized r)) (hp : Range p) :=
  (binary p hp.1 hp.lt).map (physicalRead k)

theorem physicalMeasure_eq (k : Small (normalized r)) (hp : Range p) :
    physicalMeasure k hp = (source k hp).map (restore r) := by
  rw [source,Measure.map_map (restore_cont r).measurable k.read_cont.measurable]
  rfl

instance physical_probability (k : Small (normalized r)) (hp : Range p) :
    IsProbabilityMeasure (physicalMeasure k hp) := by
  rw [physicalMeasure_eq]
  exact Measure.isProbabilityMeasure_map (restore_cont r).measurable.aemeasurable

end Critical.Cantor.Near
end
