import ChartSource

/-! Every statistic used in the cut is observable from the first n
marked pairs. Sorting is continuous even where the permutation changes. -/
noncomputable section
open MeasureTheory Measure Filter Topology Set
namespace Critical.Selected

variable {d : ℕ}

theorem continuous_side (q : Fin d) : Continuous (lastSide q) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  have h := tendsto_pi_nhds.mp hv
  have stable : ∀ᶠ n in atTop, ∀ i j, a i < a j → v n i < v n j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : a i < a j
    · obtain ⟨b,ib,bj⟩ := exists_between hij
      filter_upwards [(h i).eventually (gt_mem_nhds ib),
        (h j).eventually (lt_mem_nhds bj)] with n ni nj _
      exact ni.trans nj
    · exact Eventually.of_forall fun _ l => False.elim (hij l)
  refine tendsto_def.mpr fun U hU => ?_
  have hit : ∀ᶠ n : ℕ in atTop, ∀ i, a i = lastSide q a → v n i ∈ U := by
    apply eventually_all.mpr
    intro i
    by_cases eq : a i = lastSide q a
    · exact ((h i).eventually (show ∀ᶠ t in 𝓝 (a i), t ∈ U from eq.symm ▸ hU)).mono
        fun _ ht _ => ht
    · exact Eventually.of_forall fun _ e => False.elim (eq e)
  filter_upwards [stable,hit] with n hn he
  have m : Monotone (a ∘ Tuple.sort (v n)) := by
    intro i j hij
    by_contra! fail
    exact (Tuple.monotone_sort (v n) hij).not_gt (hn _ _ fail)
  exact he _ (congrFun (Tuple.unique_monotone m (Tuple.monotone_sort a)) q)

variable {M A : Type} [MeasurableSpace M] [MeasurableSpace A] [Nonempty A]
    [Countable A] [StandardBorelSpace A] (p : Measure (M × A)) [IsProbabilityMeasure p]

theorem observation_known (n : ℕ) : known n (observed p n) := by
  let atom (z : M × A) := -Real.log ((p.condKernel z.1).real {z.2})
  have m : Measurable (fun z : A × M => p.condKernel z.2 {z.1}) :=
    measurable_from_prod_countable_right fun a =>
      ProbabilityTheory.Kernel.measurable_coe _ (measurableSet_singleton a)
  have ma : Measurable atom := ((m.comp measurable_swap).ennreal_toReal.log).neg
  refine ⟨fun w => ∑ i : Fin n, atom (w i),
    Finset.measurable_fun_sum _ fun i _ => ma.comp (measurable_pi_apply i),?_⟩
  funext z
  exact (Fin.sum_univ_eq_sum_range (fun i => atom (pack z i)) n).symm

theorem cut_statistics {v : ℕ → Paths M A → Fin d → ℝ}
    (data : ∀ n, ∃ u : (Fin n → M × A) → Fin d → ℝ,
      Measurable u ∧ v n = u ∘ pastOf n pack) (s : ℝ) (q : Fin d) (n : ℕ) :
    known n (fun z => lastSide q (v n z)) ∧
      known n (gain s (fun j z => lastSide q (v j z)) (observed p) v n) := by
  obtain ⟨u,mu,eq⟩ := data n
  obtain ⟨t,mt,et⟩ := observation_known p n
  have m := (continuous_side q).measurable.comp mu
  refine ⟨⟨lastSide q ∘ u,m,by rw [eq]; rfl⟩,?_⟩
  refine ⟨fun w => s * lastSide q (u w) - excess (u w) (lastSide q (u w)) - t w,?_,?_⟩
  · exact ((measurable_const.mul m).sub (Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.max (m.sub ((measurable_pi_apply i).comp mu)))).sub mt
  · funext z
    simp only [gain,eq,et,Function.comp_apply]

end Critical.Selected
