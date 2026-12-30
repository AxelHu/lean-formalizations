import CommonInput.Orthogonal

/-! The terminal kernel recovered from the recorded rectangular matrix. -/

noncomputable section

namespace CommonInput

namespace Visible

open Submodule LinearMap
open scoped InnerProductSpace

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T]

theorem frame_left (e : T →ₗᵢ[ℝ] E) (t : T) : adjoint e.toLinearMap (e t) = t := by
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right]
  exact e.inner_map_map _ _

theorem frame_on_range (e : T →ₗᵢ[ℝ] E) {x : E}
    (hx : ∃ t : T, e t = x) : e (adjoint e.toLinearMap x) = x := by
  obtain ⟨t,rfl⟩ := hx
  rw [frame_left]

theorem frame_project (e : T →ₗᵢ[ℝ] E) {V : Submodule ℝ E}
    (incl : ∀ x ∈ V, ∃ t : T, e t = x) (x : E) :
    V.starProjection (e (adjoint e.toLinearMap x)) = V.starProjection x := by
  rw [← sub_eq_zero, ← map_sub, proj_zero_iff, mem_orthogonal]
  intro y hy
  obtain ⟨t,rfl⟩ := incl y hy
  rw [inner_sub_right, e.inner_map_map, adjoint_inner_right]
  exact sub_self _

/-- The rectangular map B erases J after rotation. Its Gram deficit,
put back in the terminal frame, is precisely the projector onto
the transported kernel. No dimension equality is assumed. -/
theorem terminal_kernel (e : T →ₗᵢ[ℝ] E) (O : E ≃ₗᵢ[ℝ] E)
    {V J : Submodule ℝ E} (incl : ∀ x ∈ V, ∃ t : T, e t = x)
    (send : ∀ x ∈ V, O x ∈ J) (onto : ∀ y ∈ J, ∃ x ∈ V, O x = y)
    (B : T →ₗ[ℝ] E) (shape : ∀ t, B t = Jᗮ.starProjection (O (e t))) (x : E) :
    e (adjoint e.toLinearMap x - adjoint B (B (adjoint e.toLinearMap x))) =
      V.starProjection x := by
  let t := adjoint e.toLinearMap x
  have gram : t - adjoint B (B t) = adjoint e.toLinearMap (V.starProjection x) := by
    apply ext_inner_left ℝ
    intro u
    rw [inner_sub_right, adjoint_inner_right B, shape u, shape t,
      Jᗮ.inner_starProjection_left_eq_right,
      proj_self (Jᗮ.starProjection_apply_mem _), erase_twice,
      proj_move O send onto, frame_project e incl x,
      inner_sub_right, O.inner_map_map, O.inner_map_map, e.inner_map_map,
      adjoint_inner_right e.toLinearMap u (V.starProjection x)]
    exact sub_sub_cancel _ _
  rw [gram]
  exact frame_on_range e (incl _ (V.starProjection_apply_mem _))

end Visible

end CommonInput
