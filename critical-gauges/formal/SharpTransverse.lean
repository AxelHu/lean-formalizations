import SharpGate

/-!
## Uniform projective transversality

Compactness of the real unit sphere upgrades nonconcentration at each
individual hyperplane to a common positive threshold. The dual distribution
is arbitrary and the null set is allowed to depend on the vector.
-/

noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
namespace FlagRecovery.Barrier.Passage.Sharp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] ℝ)]
  {ν : Measure (V →L[ℝ] ℝ)} [IsProbabilityMeasure ν]

theorem transverse_exists (avoid : ∀ v : V, v ≠ 0 → ∀ᵐ f ∂ν, f v ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ transverse ν δ := by
  classical
  have unit : ∃ δ : ℝ, 0 < δ ∧ ∀ v : V, ‖v‖ = 1 → 1 ≤ 2 * ν {f | δ ≤ |f v|} := by
    by_contra! fail
    let d := fun i : ℕ => (1:ℝ) / ((i : ℝ)+1)
    choose v hv bad using fun i => fail (d i) (by unfold d; positivity)
    obtain ⟨u,hu,s,hs,lim⟩ := (isCompact_sphere (0:V) 1).isSeqCompact
      (show ∀ n, v n ∈ Metric.sphere (0:V) 1 from fun n => by simp [hv n])
    have norm : ‖u‖ = 1 := by simpa using hu
    have hn : u ≠ 0 := norm_pos_iff.mp (by rw [norm]; norm_num)
    let A := fun n : ℕ => {f : V →L[ℝ] ℝ | ∀ k ≥ n, d (s k) ≤ |f (v (s k))|}
    have mono : Monotone A := fun _ _ le _ h k hk => h k (le.trans hk)
    have all : ∀ᵐ f ∂ν, f ∈ ⋃ n, A n := by
      filter_upwards [avoid u hn] with f hf
      have t : Tendsto d atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have move := (f.continuous.tendsto _).comp lim
      have ev := (t.comp hs.tendsto_atTop).eventually_lt move.abs (abs_pos.mpr hf)
      obtain ⟨n,h⟩ := eventually_atTop.1 ev
      exact Set.mem_iUnion.mpr ⟨n,fun k hk => (h k hk).le⟩
    have up : Tendsto (fun n => ν (A n)) atTop (𝓝 1) := by
      have tm := tendsto_measure_iUnion_atTop (μ := ν) mono
      have eq : (⋃ n, A n) =ᵐ[ν] Set.univ := by
        filter_upwards [all] with f hf
        exact propext ⟨fun _ => Set.mem_univ f, fun _ => hf⟩
      rwa [measure_congr eq, measure_univ] at tm
    obtain ⟨k,hk⟩ := (up.eventually_const_lt
      (by norm_num : (1:ℝ≥0∞)/2 < 1)).exists
    have cmp : ν (A k) ≤ ν {f | d (s k) ≤ |f (v (s k))|} :=
      measure_mono fun _ hf => hf k le_rfl
    have e := (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp (hk.le.trans cmp)
    rw [mul_comm] at e
    exact (bad (s k)).not_ge e
  obtain ⟨δ,pos,good⟩ := unit
  refine ⟨δ,pos,fun v => ?_⟩
  by_cases e : v = 0
  · simp [e]
  have pv := norm_pos_iff.mpr e
  have q := good (‖v‖⁻¹ • v) (by simp [norm_smul, pv.ne'])
  refine q.trans (mul_le_mul_of_nonneg_left (measure_mono ?_) (by positivity))
  intro f hf
  change δ ≤ |f (‖v‖⁻¹ • v)| at hf
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos pv,
    le_inv_mul_iff₀ pv, mul_comm] at hf
  exact hf

end FlagRecovery.Barrier.Passage.Sharp
end
