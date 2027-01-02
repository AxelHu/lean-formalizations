import TSNormalDensity
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ThinSums

variable {ι E V : Type*} [Finite ι]
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma represent [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] ℝ) :
    ∃ g : V, ∀ y, ⟪g,y⟫ = L y := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let f := LinearMap.toContinuousLinearMap L
  refine ⟨(InnerProductSpace.toDual ℝ V).symm f, fun y => ?_⟩
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma normalized_slice [FiniteDimensional ℝ V] (M : Submodule ℝ V)
    (L : V →ₗ[ℝ] ℝ) (h : ∃ x ∈ M, L x = 1) :
    ∃ z ∈ M, L z = 1 ∧ ∀ y ∈ M, L y = 1 → ⟪z,y⟫ = ‖z‖^2 := by
  obtain ⟨x, hx, hx1⟩ := h
  obtain ⟨g, hr⟩ := represent (L.domRestrict M)
  have hg (y : M) : ⟪g,y⟫ = L y := hr y
  have hpos : L g ≠ 0 := by
    intro hn
    have hg0 : g = 0 := by
      have hh := hg g
      rw [real_inner_self_eq_norm_sq, hn] at hh
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have ht := hg ⟨x,hx⟩
    rw [hg0, inner_zero_left] at ht
    exact zero_ne_one (ht.trans hx1)
  let z : V := (L g)⁻¹ • (g : V)
  have hz : z ∈ M := M.smul_mem _ g.property
  have hz1 : L z = 1 := by unfold z; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hpos]
  have hf (a : V) (ha : a ∈ M) : ⟪z,a⟫ = (L g)⁻¹ * L a := by
    unfold z
    rw [real_inner_smul_left, ← Submodule.coe_inner M g ⟨a,ha⟩, hg]
  refine ⟨z, hz, hz1, fun y hy hy1 => ?_⟩
  rw [← real_inner_self_eq_norm_sq, hf z hz, hf y hy, hz1, hy1]

/-- A fixed normal direction certifies the exact infimum, even if no
    choice of columns realizes the nearest point itself. -/
theorem normal_calibration [FiniteDimensional ℝ V]
    (F : ι → V →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {σ : E →ₗ[ℝ] ℝ} {u : E} (hu : σ u = 1) (L : V →ₗ[ℝ] ℝ)
    (hs : (normals F σ L).Nonempty) :
    ∃ z : V, z ≠ 0 ∧ z ∈ closure (normals F σ L) ∧
      (∀ m ∈ normals F σ L, ⟪z,m⟫ = ‖z‖^2) ∧
      IsGLB (norm '' (normals F σ L)) ‖z‖ := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨z, hz, hz1, he⟩ := normalized_slice (Submodule.span ℝ (normals F σ L)) L
    ⟨x, Submodule.subset_span hx, hx.1⟩
  have hne : z ≠ 0 := by intro h; rw [h,map_zero] at hz1; exact zero_ne_one hz1
  have hc := normal_density F hu L hz hz1
  have hdot (m : V) (hm : m ∈ normals F σ L) : ⟪z,m⟫ = ‖z‖^2 :=
    he m (Submodule.subset_span hm) hm.1
  refine ⟨z, hne, hc, hdot, ?_, ?_⟩
  · rintro _ ⟨m,hm,rfl⟩
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm z m)
    rw [hdot m hm, sq] at hh
    exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr hne)
  · intro b hb
    have hclosed : IsClosed {x : V | b ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
    exact closure_minimal (fun m hm => hb (Set.mem_image_of_mem norm hm)) hclosed hc

end ThinSums
