import SpectralHit

/-! Shrinking targets and summable jumps give an actual
measurable selector, with no condition on the law of the input. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace Critical.Selected.Spectral.Choice

variable {X P R : Type*} [MeasurableSpace X] [TopologicalSpace P]
    [MeasurableSpace P] [BorelSpace P]
    [MetricSpace R] [CompactSpace R] [Nonempty R]
    [MeasurableSpace R] [BorelSpace R]
    {u : X → P} {G : Set (P × R)}


abbrev Stage (G : Set (P × R)) (u : X → P) (n : ℕ) :=
  { f : X → R // Measurable f ∧ ∀ x, Near G (u x) (f x) (radius n) }

theorem stages (cl : IsClosed G) (mu : Measurable u) (full : ∀ x, ∃ v, (u x,v) ∈ G) :
    ∃ f : ℕ → X → R, (∀ n, Measurable (f n)) ∧
      (∀ x n, Near G (u x) (f n x) (radius n)) ∧
      ∀ x n, dist (f n x) (f (n+1) x) ≤ 2 * radius n := by
  obtain ⟨g,m,h⟩ := initial cl mu full
  have go (n : ℕ) (f : Stage G u n) :
      ∃ a : Stage G u (n+1), ∀ x, dist (f.val x) (a.val x) ≤ 2 * radius n := by
    obtain ⟨a,ma,near⟩ := advance cl mu n f.val f.property.1 f.property.2
    exact ⟨⟨a,ma,fun x => (near x).1⟩,fun x => (near x).2⟩
  let s : ∀ n, Stage G u n := Nat.rec ⟨g,m,h⟩ fun n f => (go n f).choose
  exact ⟨fun n => (s n).val,fun n => (s n).property.1,
    fun x n => (s n).property.2 x,fun x n => (go n (s n)).choose_spec x⟩

theorem select (cl : IsClosed G) (mu : Measurable u) (full : ∀ x, ∃ v, (u x,v) ∈ G) :
    ∃ f : X → R, Measurable f ∧ ∀ x, (u x,f x) ∈ G := by
  obtain ⟨s,m,near,le⟩ := stages cl mu full
  have c (x : X) : CauchySeq (fun n => s n x) :=
    cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (le x)
  choose f lim using fun x => cauchySeq_tendsto_of_complete (c x)
  refine ⟨f,measurable_of_tendsto_metrizable m (tendsto_pi_nhds.mpr lim),?_⟩
  intro x
  choose v hv dv using near x
  have d : Tendsto (fun n => dist (v n) (s n x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num))
      (fun _ => dist_nonneg) dv
  have t : Tendsto v atTop (𝓝 (f x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [d.eventually (gt_mem_nhds (half_pos he)),
      Metric.tendsto_nhds.mp (lim x) (ε/2) (half_pos he)] with n a b
    exact (dist_triangle _ (s n x) _).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))
  exact cl.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds t) (Eventually.of_forall hv)
end Critical.Selected.Spectral.Choice
end
