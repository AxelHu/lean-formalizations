import TSLast
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FunProp
noncomputable section
open Filter Topology
open scoped RealInnerProductSpace
namespace ThinSums

variable {ι E V : Type*} [Finite ι]
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normal vectors compatible with some choice in each affine family of
    columns. The common normalization is fixed by a linear functional. -/
def normals (F : ι → V →ₗ[ℝ] E →ₗ[ℝ] ℝ) (σ : E →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ) :
    Set V := {n | L n = 1 ∧ ∀ i, ∃ p, σ p = 1 ∧ F i n p = 0}

lemma can_adjust (A : E →ₗ[ℝ] ℝ) {σ : E →ₗ[ℝ] ℝ} {u v : E}
    (hu : σ u = 1) (hv : σ v = 0) (ha : A v ≠ 0) :
    ∃ p, σ p = 1 ∧ A p = 0 := by
  refine ⟨u - (A u / A v) • v, ?_, ?_⟩
  · simp [hv, hu]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ha, sub_self]

lemma eventually_avoids {x y : ℝ} (hy : y ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t*y ≠ 0 := by
  by_cases hx : x = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [hx] using mul_ne_zero (ne_of_gt (show 0 < t from ht)) hy
  have hc : Continuous (fun t : ℝ => x + t*y) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t*y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact ht.eventually_ne hx

/-- The affine slice of the span is contained in the closure. In
    codimension one, any such normalized vector annihilating the
    chosen columns has to be their actual oriented normal. -/
theorem normal_density (F : ι → V →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    {σ : E →ₗ[ℝ] ℝ} {u : E} (hu : σ u = 1) (L : V →ₗ[ℝ] ℝ)
    {n : V} (hn : n ∈ Submodule.span ℝ (normals F σ L)) (hn1 : L n = 1) :
    n ∈ closure (normals F σ L) := by
  classical
  let M := Submodule.span ℝ (normals F σ L)
  let good (i : ι) := ∃ v, σ v = 0 ∧ ∃ m ∈ M, F i m v ≠ 0
  have hs (i : Subtype good) : ∃ v, σ v = 0 ∧ ∃ m ∈ M, F i m v ≠ 0 := i.property
  choose v hv hnz using hs
  obtain ⟨g, hg, hgne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    M (fun i : Subtype good => (F i).flip (v i)) hnz
  have hactual (i : ι) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ p, σ p = 1 ∧ F i (n + t • g) p = 0 := by
    by_cases hi : good i
    · let j : Subtype good := ⟨i, hi⟩
      have hg1 : F i g (v j) ≠ 0 := hgne j
      filter_upwards [eventually_avoids (x := F i n (v j)) hg1] with t ht
      exact can_adjust _ hu (hv j) (by simpa using ht)
    · have hin : M ≤ ((F i).flip u).ker := by
        apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨p, hp, hz⟩ := hx.2 i
        have hx' : F i x (u - p) = 0 := by
          by_contra hne
          exact hi ⟨u - p, by simp [hu, hp], x, Submodule.subset_span hx, hne⟩
        rw [map_sub, hz, sub_zero] at hx'
        exact LinearMap.mem_ker.mpr hx'
      exact Eventually.of_forall fun t =>
        ⟨u, hu, LinearMap.mem_ker.mp (hin (M.add_mem hn (M.smul_mem t hg)))⟩
  let f (t : ℝ) := (1 + t * L g)⁻¹ • (n + t • g)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 n) := by
    have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
    simpa [f] using hf.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto hlim
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 + t * L g ≠ 0 := by
    have hc : Continuous (fun t : ℝ => 1 + t * L g) := by fun_prop
    exact (hc.continuousWithinAt (x := 0)).tendsto.eventually_ne (by simp)
  filter_upwards [hp, eventually_all.mpr hactual] with t ht h
  refine ⟨?_, fun i => ?_⟩
  · unfold f
    rw [map_smul, map_add, map_smul, hn1, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ ht]
  · obtain ⟨p, hp, hz⟩ := h i
    refine ⟨p, hp, ?_⟩
    unfold f
    rw [map_smul, LinearMap.smul_apply, hz, smul_zero]

end ThinSums
