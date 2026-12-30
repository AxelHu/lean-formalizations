open Similarities

/-- In dimension one the only possible strict loss is at the zero
subspace. In nats, the information of the point is the smaller
of the Lyapunov rate and the exact restricted-product rate. -/
theorem IntegrableWords.line [Countable A] (d : IntegrableWords p S)
    (dim : Module.finrank ℝ E = 1) :
    Tendsto (fun n : ℕ => S.entropy p ⊥ n / n) atTop (𝓝 (S.speed p ⊥)) ∧
    Ball.Hausdorff (S.measure p) (min 1 (S.speed p ⊥ / Trip.chi p S.ρ)) ∧
    S.hn p - S.hV p ⊥ = min (Trip.chi p S.ρ) (S.speed p ⊥) := by
  have z : S.stable p ⊥ := ⟨bot_le,fun a => by
    change (⊥ : Submodule ℝ E).map (S.f a).linear.toLinearMap = _
    rw [Submodule.map_bot]⟩
  have cap : S.D p ⊥ ≤ 1 := by
    haveI : IsProbabilityMeasure (S.measure p) :=
      Measure.isProbabilityMeasure_map S.measurable.aemeasurable
    have b := Similarities.affine_rank (V := ⊤) d.exact 0
      (ae_of_all _ fun _ => Submodule.mem_top)
    simpa [dimension,dim] using b
  have pc := d.positive_chi
  have r : S.D p ⊥ = min 1 (S.speed p ⊥ / Trip.chi p S.ρ) := by
    refine le_antisymm (le_min cap ((le_div_iff₀' pc).mpr (d.entropy_bound z))) ?_
    by_contra! bad
    obtain ⟨low,lost⟩ := lt_min_iff.mp bad
    have strict := (lt_div_iff₀' pc).mp lost
    have more : ⊥ < (S.carrier p).direction := by
      refine bot_lt_iff_ne_bot.mpr fun h => ?_
      have zero := d.zero_speed
      rw [h] at zero
      exact strict.not_ge (zero.trans_le (mul_nonneg pc.le (d.nonnegative z)))
    apply d.no_gap dim
    refine ⟨⊥,z,more,?_,strict⟩
    intro U inv lt
    have one : 1 ≤ dimension U := by
      have ne := Submodule.finrank_lt_finrank_of_lt lt
      rw [finrank_bot] at ne
      unfold dimension
      exact_mod_cast ne
    have e : dimension (⊥ : Submodule ℝ E) = 0 := by simp [dimension]
    linarith only [e,one,low,d.nonnegative inv]
  refine ⟨d.speed_limit z, r ▸ d.exact, ?_⟩
  have eq : S.hn p - S.hV p ⊥ = S.D p ⊥ * Trip.chi p S.ρ :=
    (div_mul_cancel₀ _ pc.ne').symm
  rw [eq, r, min_mul_of_nonneg _ _ pc.le, one_mul, div_mul_cancel₀ _ pc.ne']
