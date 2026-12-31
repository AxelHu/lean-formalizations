module

public import CommutingLifts.LieVerticesKlyRoot
public import CommutingLifts.LieVerticesKlyPeriod

/-!
# The primitive cyclic projection and its identity coefficient
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}

variable {ξ : K}

/-- The twisted full cycle. Its fixed vectors have eigenvalue ξ
for the untwisted action. -/
def twist (n : ℕ) (ξ : K) : GroupRing K n :=
  ξ⁻¹ • monomial K (cycle n n)

def average (n : ℕ) (ξ : K) : GroupRing K n :=
  (n : K)⁻¹ • ∑ i ∈ range n, (twist n ξ)^i

theorem twist_power (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    (twist n ξ)^n = 1 := by
  rw [twist,smul_pow,monomial,← map_pow,full_period hn,map_one,
    hξ.inv.pow_eq_one,one_smul]

theorem twist_transform (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    twist n ξ * transform n ξ = transform n ξ := by
  rw [twist,smul_mul_assoc,transform_rotation hn hξ,inv_smul_smul₀ (hξ.ne_zero (by omega))]

theorem twist_average (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    twist n ξ * average n ξ = average n ξ := by
  have h := mul_geom_sum (twist n ξ) n
  rw [sub_mul,one_mul,twist_power hn hξ,sub_self,sub_eq_zero] at h
  rw [average,mul_smul_comm,h]

theorem average_identity (hn : 1 ≤ n) (ξ : K) : (average n ξ).coeff 1 = (n : K)⁻¹ := by
  rw [average,MonoidAlgebra.coeff_smul,smul_apply,MonoidAlgebra.coeff_sum,_root_.sum_apply,
    sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · rw [pow_zero,MonoidAlgebra.one_def,MonoidAlgebra.coeff_single,Finsupp.single_eq_same,
      smul_eq_mul,mul_one]
  intro i hi hi₀
  have he := power_nontrivial (show 1 ≤ i by omega) (mem_range.mp hi)
  rw [twist,smul_pow,monomial,← map_pow,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_smul,
    smul_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (Ne.symm he),smul_zero]

variable [CharZero K]

theorem average_fixed (hn : 1 ≤ n) {a : GroupRing K n} (ha : twist n ξ * a = a) :
    average n ξ * a = a := by
  have h (i : ℕ) : (twist n ξ)^i * a = a := by
    induction i with
    | zero => rw [pow_zero,one_mul]
    | succ i ih => rw [pow_succ,mul_assoc,ha,ih]
  rw [average,smul_mul_assoc,sum_mul]
  simp only [h,sum_const,card_range]
  rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]

theorem average_idempotent (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    IsIdempotentElem (average n ξ) :=
  average_fixed hn (twist_average hn hξ)

theorem average_transform (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    average n ξ * transform n ξ = transform n ξ :=
  average_fixed hn (twist_transform hn hξ)

end
end CommutingLifts.LieVertices.Kly
