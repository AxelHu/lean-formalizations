module

public import CommutingLifts.LieVerticesKlyMajor
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The normalized major-index transform
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}

variable {ξ : K}

/-- The coefficient of a word is ξ raised to the negative of
its major index. No conjugation or ordering of the field is used. -/
def major (n : ℕ) (ξ : K) : GroupRing K n :=
  weighted n (fun i => (ξ⁻¹)^i) n

def factor (n : ℕ) (ξ : K) : K :=
  ∏ i ∈ Ico 1 n, (1 - (ξ⁻¹)^i)

def transform (n : ℕ) (ξ : K) : GroupRing K n :=
  (factor n ξ)⁻¹ • major n ξ

theorem factor_ne_zero (hξ : IsPrimitiveRoot ξ n) : factor n ξ ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [mem_Ico] at hi
  exact sub_ne_zero.mpr (hξ.inv.pow_ne_one_of_pos_of_lt (by omega) hi.2).symm

theorem major_rotation (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    monomial K (cycle n n) * major n ξ = ξ • major n ξ := by
  ext g
  rw [shift_coeff,MonoidAlgebra.coeff_smul,smul_apply,smul_eq_mul]
  apply mul_right_cancel₀ (inv_ne_zero (hξ.ne_zero (by omega)))
  rw [mul_comm ξ, mul_assoc, mul_inv_cancel₀ (hξ.ne_zero (by omega)),mul_one]
  exact rotation_identity hn g _ hξ.inv.pow_eq_one

theorem dynkin_major (hn : 1 ≤ n) (ξ : K) :
    omegaElement K n * major n ξ = factor n ξ • omegaElement K n :=
  descent_action hn _

theorem transform_rotation (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    monomial K (cycle n n) * transform n ξ = ξ • transform n ξ := by
  rw [transform,mul_smul_comm,major_rotation hn hξ,smul_comm]

theorem dynkin_transform (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    omegaElement K n * transform n ξ = omegaElement K n := by
  rw [transform,mul_smul_comm,dynkin_major hn,inv_smul_smul₀ (factor_ne_zero hξ)]

theorem major_identity (n : ℕ) (ξ : K) : (major n ξ).coeff 1 = 1 := by
  rw [major,all_edges]
  simp [edge,one_pos]

end
end CommutingLifts.LieVertices.Kly
