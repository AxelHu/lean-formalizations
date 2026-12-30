import CommonInput.Orthogonal

/-! Passing from algebraic copies to whole projected similarities. -/

noncomputable section

namespace CommonInput

namespace Visible

open Submodule

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [FiniteDimensional ℝ T]

omit [FiniteDimensional ℝ E] in
theorem push_agreement (P : T →ₗ[ℝ] E) {J' : Submodule ℝ T}
    {J : Submodule ℝ E} (hJ : J'.map P ≤ J) {x y : T}
    (he : J'ᗮ.starProjection x = J'ᗮ.starProjection y) :
    P x - P y ∈ J := by
  rw [← map_sub]
  exact hJ (mem_map.mpr ⟨x-y, (off_equal_iff _ _ _).mp he, rfl⟩)

/-- Test lifted rotations on a preimage of the terminal span, then
test the normal part in the original space. There is no interchange
of a projection and the map P. -/
theorem descend_linear (P : T →ₗ[ℝ] E)
    {W J' : Submodule ℝ T} {V U J B : Submodule ℝ E}
    (hJ : J'.map P ≤ J) (lift : V ≤ W.map P) (hU : B ≤ U) (hB : B ≤ Jᗮ)
    (R S : E ≃ₗᵢ[ℝ] E) (R' S' : T ≃ₗᵢ[ℝ] T)
    (ontoR : ∀ y ∈ U, ∃ x ∈ V, R x = y) (ontoS : ∀ y ∈ U, ∃ x ∈ V, S x = y)
    (intR : ∀ z, P (R' z) = R (P z)) (intS : ∀ z, P (S' z) = S (P z))
    (agree : ∀ z, J'ᗮ.starProjection (R' (W.starProjection z)) =
      J'ᗮ.starProjection (S' (W.starProjection z))) (x : E) :
    B.starProjection (R x) = B.starProjection (S x) := by
  rw [read_on_span R hU ontoR, read_on_span S hU ontoS]
  obtain ⟨z,hz,he⟩ := mem_map.mp (lift (V.starProjection_apply_mem x))
  have eq := push_agreement P hJ (agree z)
  rw [proj_self hz, intR, intS, he] at eq
  exact restrict_kernel hB eq

/-- A single lifted common input in addition to the linear test
suffices for equality of the actual projected affine maps on E. -/
theorem descend_affine (P : T →ₗ[ℝ] E)
    {W J' : Submodule ℝ T} {V U J B : Submodule ℝ E}
    (hJ : J'.map P ≤ J) (lift : V ≤ W.map P) (hU : B ≤ U) (hB : B ≤ Jᗮ)
    (R S : E ≃ₗᵢ[ℝ] E) (R' S' : T ≃ₗᵢ[ℝ] T)
    (ontoR : ∀ y ∈ U, ∃ x ∈ V, R x = y) (ontoS : ∀ y ∈ U, ∃ x ∈ V, S x = y)
    (intR : ∀ z, P (R' z) = R (P z)) (intS : ∀ z, P (S' z) = S (P z))
    (agree : ∀ z, J'ᗮ.starProjection (R' (W.starProjection z)) =
      J'ᗮ.starProjection (S' (W.starProjection z)))
    (r : ℝ) (b c z : T)
    (input : J'ᗮ.starProjection (b + r • R' z) = J'ᗮ.starProjection (c + r • S' z)) :
    (P b + r • R (P z)) - (P c + r • S (P z)) ∈ J ∧
    ∀ x, B.starProjection (P b + r • R x) = B.starProjection (P c + r • S x) := by
  have hk := push_agreement P hJ input
  rw [map_add, map_add, map_smul, map_smul, intR, intS] at hk
  refine ⟨hk, ?_⟩
  have lin := descend_linear P hJ lift hU hB R S R' S' ontoR ontoS intR intS agree
  have eq := restrict_kernel hB hk
  rw [map_add, map_add, map_smul, map_smul, lin] at eq
  intro x
  rw [map_add, map_add, map_smul, map_smul, lin, add_right_cancel eq]

end Visible

end CommonInput
