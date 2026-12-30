import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Restrictions of rotations to moving subspaces and exact readings. -/

noncomputable section

namespace CommonInput

namespace Visible

open Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem proj_self {L : Submodule ℝ E} {x : E} (hx : x ∈ L) :
    L.starProjection x = x :=
  starProjection_mem_subspace_eq_self (⟨x,hx⟩ : L)

theorem proj_zero_iff {L : Submodule ℝ E} {x : E} :
    L.starProjection x = 0 ↔ x ∈ Lᗮ := by
  constructor
  · intro h
    have hh := sub_starProjection_mem_orthogonal (K := L) x
    rwa [h, sub_zero] at hh
  · intro h
    have h' := proj_self h
    rw [starProjection_orthogonal] at h'
    exact sub_eq_self.mp (show x - L.starProjection x = x from h')

theorem off_equal_iff (J : Submodule ℝ E) (x y : E) :
    Jᗮ.starProjection x = Jᗮ.starProjection y ↔ x - y ∈ J := by
  rw [← sub_eq_zero, ← map_sub, proj_zero_iff, orthogonal_orthogonal]

theorem restrict_kernel {B J : Submodule ℝ E} (h : B ≤ Jᗮ)
    {x y : E} (he : x - y ∈ J) : B.starProjection x = B.starProjection y := by
  rw [← sub_eq_zero, ← map_sub, proj_zero_iff]
  apply orthogonal_le h
  rwa [orthogonal_orthogonal]

omit [FiniteDimensional ℝ E] in
theorem orthogonal_image (O : E ≃ₗᵢ[ℝ] E) (V U : Submodule ℝ E)
    (onto : ∀ y ∈ U, ∃ x ∈ V, O x = y) {z : E} (hz : z ∈ Vᗮ) : O z ∈ Uᗮ := by
  rw [mem_orthogonal]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := onto y hy
  rw [O.inner_map_map]
  exact (mem_orthogonal _ _).mp hz x hx

/-- In order to read the projection onto B of an entire rotation,
it suffices to know its action on the terminal subspace V. -/
theorem read_on_span (O : E ≃ₗᵢ[ℝ] E) {V U B : Submodule ℝ E} (h : B ≤ U)
    (onto : ∀ y ∈ U, ∃ x ∈ V, O x = y) (x : E) :
    B.starProjection (O x) = B.starProjection (O (V.starProjection x)) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, proj_zero_iff]
  exact orthogonal_le h (orthogonal_image O V U onto (sub_starProjection_mem_orthogonal _))

theorem proj_move (O : E ≃ₗᵢ[ℝ] E) {V J : Submodule ℝ E}
    (send : ∀ x ∈ V, O x ∈ J) (onto : ∀ y ∈ J, ∃ x ∈ V, O x = y) (x : E) :
    J.starProjection (O x) = O (V.starProjection x) := by
  have h := orthogonal_image O V J onto (sub_starProjection_mem_orthogonal x)
  rw [map_sub, ← proj_zero_iff, map_sub, sub_eq_zero] at h
  exact h.trans (proj_self (send _ (V.starProjection_apply_mem x)))

theorem erase_twice {J : Submodule ℝ E} (x : E) :
    Jᗮ.starProjection x = x - J.starProjection x := by
  rw [starProjection_orthogonal]
  rfl

end Visible

end CommonInput
