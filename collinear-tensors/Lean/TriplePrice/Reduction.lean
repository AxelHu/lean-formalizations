module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Reduction after imposing linear equations

The image of an arbitrary module under a semilinear reduction loses at
most one dimension per equation over a chain ring. No finite generation
hypothesis on the module or discreteness of a valuation is needed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice

open Module
open scoped Classical

variable {R k M V J : Type*} [CommRing R] [Field k]
  {σ : R →+* k} [RingHomSurjective σ]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

section
variable [PreValuationRing R]

/-- One linear equation, even when its coefficients or right pivot all
reduce to zero. The map reducing the allowed vectors is arbitrary. -/
theorem reduction_ker_one (π : M →ₛₗ[σ] V) (U : Submodule R M) (f : M →ₗ[R] R) :
    finrank k (U.map π) ≤ finrank k ((U ⊓ LinearMap.ker f).map π) + 1 := by
  let W := (U ⊓ LinearMap.ker f).map π
  by_cases h : ∀ x ∈ U, π x ∈ W
  · have hu : U.map π ≤ W := by
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    exact (Submodule.finrank_mono hu).trans (Nat.le_succ _)
  push Not at h
  obtain ⟨x, hx, hnx⟩ := h
  have hz : π x ≠ 0 := fun he => hnx (he.symm ▸ W.zero_mem)
  let A := W ⊔ Submodule.span k {π x}
  have hW : W ≤ A := le_sup_left
  have hA : π x ∈ A :=
    (show Submodule.span k {π x} ≤ A from le_sup_right) (Submodule.subset_span (by simp))
  have sub (u v : M) (hu : u ∈ U) (hv : v ∈ U) (c : R) (he : f u = f v * c) :
      π u - σ c • π v ∈ W := by
    refine ⟨u - c • v, ⟨U.sub_mem hu (U.smul_mem _ hv), ?_⟩, ?_⟩
    · change f (u - c • v) = 0
      rw [map_sub, map_smul, smul_eq_mul, he, mul_comm, sub_self]
    · rw [map_sub, LinearMap.map_smulₛₗ]
  have hle : U.map π ≤ A := by
    rintro _ ⟨y, hy, rfl⟩
    rcases ValuationRing.dvd_total (f x) (f y) with ⟨c, he⟩ | ⟨c, he⟩
    · simpa using A.add_mem (hW (sub y x hy hx c he)) (A.smul_mem (σ c) hA)
    · have hy' := sub x y hx hy c he
      have hn : σ c ≠ 0 := by
        intro heq
        apply hnx
        simpa [heq] using hy'
      have hs : σ c • π y ∈ A := by
        simpa using A.sub_mem hA (hW hy')
      simpa [smul_smul, hn] using A.smul_mem (σ c)⁻¹ hs
  apply (Submodule.finrank_mono hle).trans
  change finrank k ↥(W ⊔ Submodule.span k {π x}) ≤ finrank k W + 1
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span k {π x})
  rw [finrank_span_singleton hz] at hdim
  omega

/-- The residue codimension of a simultaneous kernel is bounded by
the number of equations, uniformly over all starting submodules. -/
theorem reduction_ker [Fintype J] (π : M →ₛₗ[σ] V) (U : Submodule R M)
    (f : M →ₗ[R] (J → R)) :
    finrank k (U.map π) ≤ finrank k ((U ⊓ LinearMap.ker f).map π) + Fintype.card J := by
  let K : J → Submodule R M := fun j => LinearMap.ker ((LinearMap.proj j).comp f)
  have claim (s : Finset J) :
      finrank k (U.map π) ≤ finrank k ((U ⊓ s.inf K).map π) + s.card := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty, inf_eq_left.mpr (show U ≤ ⊤ from le_top)]
               simp
    | @insert j s hj ih =>
        rw [Finset.inf_insert, Finset.card_insert_of_notMem hj, inf_comm (K j), ← inf_assoc]
        have h := reduction_ker_one π (U ⊓ s.inf K) ((LinearMap.proj j).comp f)
        change finrank k ((U ⊓ s.inf K).map π) ≤
          finrank k (((U ⊓ s.inf K) ⊓ K j).map π) + 1 at h
        omega
  have hker : Finset.univ.inf K = LinearMap.ker f := by
    ext x
    rw [Finset.inf_univ_eq_iInf, Submodule.mem_iInf, LinearMap.mem_ker]
    simp [funext_iff]
  have h := claim Finset.univ
  rw [hker, Finset.card_univ] at h
  exact h

/-- A reduction comparison in the form used for a lattice index bound.
The scaled smaller lattice contains all points satisfying these equations. -/
theorem loss_le_equations [Fintype J] (π : M →ₛₗ[σ] V) (U : Submodule R M)
    (W : Submodule k V) (f : M →ₗ[R] (J → R))
    (h : ∀ x ∈ U, f x = 0 → π x ∈ W) :
    finrank k (U.map π) ≤ finrank k ↥(U.map π ⊓ W) + Fintype.card J := by
  refine (reduction_ker π U f).trans (Nat.add_le_add ?_ le_rfl)
  apply Submodule.finrank_mono
  rintro _ ⟨x, ⟨hx, hf⟩, rfl⟩
  exact ⟨⟨x, hx, rfl⟩, h x hx (LinearMap.mem_ker.mp hf)⟩

end

end TriplePrice
