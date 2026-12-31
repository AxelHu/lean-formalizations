module

public import CommutingLifts.LieVerticesKlyRelations
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The major-index transform realizes the primitive eigenspace
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} {ξ : K} (ρ : Representation K (Sn n) M)

local notation "A" => ρ.asAlgebraHom

theorem into_eigenspace (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) (x : M) :
    A (transform n ξ) x ∈ End.eigenspace (ρ (cycle n n)) ξ := by
  rw [End.mem_eigenspace_iff,← ρ.asAlgebraHom_of,← mul_apply_eq_comp,← map_mul,
    transform_rotation hn hξ,map_smul,LinearMap.smul_apply]

theorem twist_fixed (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) {y : M}
    (hy : y ∈ End.eigenspace (ρ (cycle n n)) ξ) :
    A (twist n ξ) y = y := by
  rw [twist,map_smul,monomial,ρ.asAlgebraHom_of,LinearMap.smul_apply,
    End.mem_eigenspace_iff.mp hy,inv_smul_smul₀ (hξ.ne_zero (by omega))]

theorem dynkin_in_range (x : M) :
    A (dynkin K n) x ∈ (A (omegaElement K n)).range := by
  refine ⟨(n : K)⁻¹ • x,?_⟩
  rw [dynkin,map_smul,map_smul,LinearMap.smul_apply]

variable [CharZero K]

theorem fixes_eigenspace (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) {y : M}
    (hy : y ∈ End.eigenspace (ρ (cycle n n)) ξ) :
    A (average n ξ) y = y := by
  have h (i : ℕ) : A ((twist n ξ)^i) y = y := by
    induction i with
    | zero => rw [pow_zero,map_one,one_apply_eq_self]
    | succ i ih =>
      rw [pow_succ,map_mul,mul_apply_eq_comp,twist_fixed ρ hn hξ hy,ih]
  rw [average,map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply]
  simp only [h,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]

theorem transform_fixes (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) {y : M}
    (hy : y ∈ End.eigenspace (ρ (cycle n n)) ξ) :
    A (transform n ξ) y = y := by
  calc
    _ = A (transform n ξ) (A (average n ξ) y) := by rw [fixes_eigenspace ρ hn hξ hy]
    _ = y := by rw [← mul_apply_eq_comp,← map_mul,transform_average hn hξ,
      fixes_eigenspace ρ hn hξ hy]

theorem transform_range (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    (A (transform n ξ)).range = End.eigenspace (ρ (cycle n n)) ξ := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact into_eigenspace ρ hn hξ y
  intro h
  exact ⟨x,transform_fixes ρ hn hξ h⟩

end
end CommutingLifts.LieVertices.Kly
