import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
noncomputable section
open Finset
namespace ThinSums

variable {𝕜 ι E V : Type*} [Field 𝕜]
variable [AddCommGroup E] [Module 𝕜 E] [AddCommGroup V] [Module 𝕜 V]

/-- Every choice of one normalized vector per block has independent images. -/
def FullColumns (A : ι → E →ₗ[𝕜] V) (σ : E →ₗ[𝕜] 𝕜) : Prop :=
  ∀ p : ι → E, (∀ i, σ (p i) = 1) → LinearIndependent 𝕜 (fun i => A i (p i))

/-- A reading which vanishes on the kernel descends to the output space.
    No finite dimensionality of the ambient space is used. -/
lemma factor_reading (T : E →ₗ[𝕜] V) (f : E →ₗ[𝕜] 𝕜) (h : T.ker ≤ f.ker) :
    ∃ L : V →ₗ[𝕜] 𝕜, ∀ x, L (T x) = f x := by
  let g := (T.ker.liftQ f h).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend g
  refine ⟨L, fun x => ?_⟩
  have hx := LinearMap.congr_fun hL ⟨T x, LinearMap.mem_range_self T x⟩
  change L (T x) = (T.ker.liftQ f h) (T.quotKerEquivRange.symm ⟨T x, _⟩) at hx
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at hx
  exact hx

/-- A whole subspace covered by finitely many kernels lies in one of them. -/
lemma one_reading [Infinite 𝕜] [Finite ι] (T : E →ₗ[𝕜] V)
    (f : ι → E →ₗ[𝕜] 𝕜) (h : ∀ x, T x = 0 → ∃ i, f i x = 0) :
    ∃ i, ∃ L : V →ₗ[𝕜] 𝕜, ∀ x, L (T x) = f i x := by
  by_cases H : ∃ i, T.ker ≤ (f i).ker
  · obtain ⟨i, hi⟩ := H
    exact ⟨i, factor_reading T _ hi⟩
  have hne (i : ι) : ∃ x ∈ T.ker, f i x ≠ 0 := by
    by_contra! hzero
    exact H ⟨i, fun x hx => LinearMap.mem_ker.mpr (hzero x hx)⟩
  obtain ⟨x, hx, hn⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T.ker f hne
  obtain ⟨i, hi⟩ := h x (LinearMap.mem_ker.mp hx)
  exact (hn i hi).elim

/-- The first coefficient can be read without knowing any of the
    zero-sum components. The input dimension may be arbitrary. -/
theorem first_pivot [Infinite 𝕜] [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → E →ₗ[𝕜] V} {σ : E →ₗ[𝕜] 𝕜} (h : FullColumns A σ) :
    ∃ i, ∃ L : V →ₗ[𝕜] 𝕜, ∀ j x, L (A j x) = if j = i then σ x else 0 := by
  let T : (ι → E) →ₗ[𝕜] V :=
    ∑ i, (A i).comp (LinearMap.proj i)
  let f : ι → (ι → E) →ₗ[𝕜] 𝕜 := fun i => σ.comp (LinearMap.proj i)
  have form (x : ι → E) : T x = ∑ i, A i (x i) := by
    simp [T, LinearMap.sum_apply]
  have cover (x : ι → E) (hx : T x = 0) : ∃ i, f i x = 0 := by
    by_contra! h0
    have hn (i : ι) : σ (x i) ≠ 0 := h0 i
    let p (i : ι) := (σ (x i))⁻¹ • x i
    have hp (i : ι) : σ (p i) = 1 := by simp [p, hn i]
    have hz : ∑ i, σ (x i) • A i (p i) = 0 := by
      rw [← hx, form]
      exact sum_congr rfl (fun i _ => by simp [p, smul_smul, hn i])
    let i := Classical.arbitrary ι
    exact hn i (Fintype.linearIndependent_iff.mp (h p hp) _ hz i)
  obtain ⟨i, L, hL⟩ := one_reading T f cover
  refine ⟨i, L, fun j x => ?_⟩
  have he := hL (Pi.single j x)
  rw [form, sum_eq_single j] at he
  · by_cases hij : j = i
    · subst j
      simpa [f] using he
    · simpa [f, hij, Ne.symm hij] using he
  · intro k _ hk
    simp [hk]
  · simp

end ThinSums
