omit [Countable A] [MeasurableSingletonClass A] in
/-- With no moving subspace there are no visible moving coordinates.
The exponent of the level-counting bound can be zero. -/
theorem immobile (noMotion : F = ⊥) :
    sparse (moving S p W e o F w) n C 0 := by
  intro X hx
  have null : X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨x,y,i,v⟩ := hx j hj
    have hn := v.pos
    have triv (z : Space K) : Orbit.active F z = 0 := by
      have h := split_plane F z
      rw [noMotion, Submodule.starProjection_bot, ContinuousLinearMap.zero_apply, add_zero] at h
      exact sub_eq_zero.mpr (by rw [noMotion,h])
    simp only [moving, triv, sub_self, abs_zero, lt_self_iff_false] at hn
  simp [null]
