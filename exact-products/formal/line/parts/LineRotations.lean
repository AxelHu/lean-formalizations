open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor
open scoped RealInnerProductSpace

/-- Reflections need not be excluded. The open unit ball about the
identity in the one-dimensional orthogonal group is a singleton. -/
theorem line_rotations {K : Type*} [Fintype K]
    (dim : finrank ℝ (Space K) = 1) (H : Subgroup (Orbit.Turn K)) :
    Rotor.inert H = ⊤ := by
  apply top_unique
  intro x _
  refine Rotor.fixed_iff.mpr ⟨1, one_pos, ?_⟩
  intro U _ h
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one dim hx (U x)
  have pos := norm_pos_iff.mpr hx
  have norm : |t| = 1 := by
    have h₁ := congrArg norm ht
    rw [norm_smul, Real.norm_eq_abs, U.norm_map] at h₁
    exact (mul_right_cancel₀ pos.ne' (h₁.trans (one_mul _).symm))
  rcases eq_or_eq_neg_of_abs_eq norm with e | e
  · rwa [e, one_smul, eq_comm] at ht
  have near := (Rotor.step_eval U x).trans_lt (mul_lt_mul_of_pos_right h pos)
  have diff : (-1:ℝ) • x - x = (-2:ℝ) • x := by
    rw [show (-2:ℝ) = -1 - 1 by norm_num, sub_smul, one_smul]
  rw [← ht, e, diff, norm_smul, Real.norm_eq_abs] at near
  norm_num at near
  linarith
