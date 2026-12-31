module

public import CommutingLifts.LieVerticesKlyAverage
public import CommutingLifts.LieVerticesKlyTrace
public import CommutingLifts.LieVerticesSmallWever

/-!
# The three projectors and both absorption identities
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Kly
noncomputable section

open Module Finset Dynkin Equiv
open scoped Classical

variable {K : Type} [Field K] {n j k : ℕ}

variable {ξ : K}

def dynkin (K : Type) [Field K] (n : ℕ) : GroupRing K n :=
  (n : K)⁻¹ • omegaElement K n

theorem dynkin_normalized (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    dynkin K n * transform n ξ = dynkin K n := by
  rw [dynkin,smul_mul_assoc,dynkin_transform hn hξ]

theorem dynkin_identity (K : Type) [Field K] (hn : 1 ≤ n) :
    (dynkin K n).coeff 1 = (n : K)⁻¹ := by
  rw [dynkin,MonoidAlgebra.coeff_smul,smul_apply,omega_identity K hn,smul_eq_mul,mul_one]

variable [CharZero K]

theorem dynkin_left (K : Type) [Field K] [CharZero K] (hn : 1 ≤ n) :
    dynkin K n * omegaElement K n = omegaElement K n := by
  rw [dynkin,smul_mul_assoc,Small.dynkin_square K hn,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]

theorem dynkin_idempotent (K : Type) [Field K] [CharZero K] (hn : 1 ≤ n) :
    IsIdempotentElem (dynkin K n) := by
  change dynkin K n * ((n : K)⁻¹ • omegaElement K n) = _
  rw [mul_smul_comm,dynkin_left K hn]
  rfl

theorem sandwich (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    transform n ξ * dynkin K n * average n ξ = average n ξ :=
  absorb (dynkin_idempotent K hn) (average_idempotent hn hξ)
    (dynkin_normalized hn hξ) (average_transform hn hξ)
    ((dynkin_identity K hn).trans (average_identity hn ξ).symm)

theorem transform_dynkin (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    transform n ξ * dynkin K n = transform n ξ := by
  have h := congrArg (· * transform n ξ) (sandwich hn hξ)
  rw [mul_assoc,average_transform hn hξ,mul_assoc,dynkin_normalized hn hξ] at h
  exact h

theorem transform_average (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    transform n ξ * average n ξ = average n ξ := by
  have h := sandwich hn hξ
  rw [transform_dynkin hn hξ] at h
  exact h

theorem transform_idempotent (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    IsIdempotentElem (transform n ξ) := by
  calc
    transform n ξ * transform n ξ = transform n ξ * (average n ξ * transform n ξ) := by
      rw [average_transform hn hξ]
    _ = transform n ξ := by rw [← mul_assoc,transform_average hn hξ,average_transform hn hξ]

/-- The exact scalar follows from cyclicity. Only its nonvanishing was
needed in the projection argument. -/
theorem factor_eq (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) : factor n ξ = (n : K) := by
  have h := cyclic_coeff (transform n ξ) (dynkin K n)
  rw [transform_dynkin hn hξ,dynkin_normalized hn hξ,dynkin_identity K hn,transform,
    MonoidAlgebra.coeff_smul,smul_apply,major_identity,smul_eq_mul,mul_one] at h
  exact inv_injective h

theorem omega_major (hn : 1 ≤ n) (hξ : IsPrimitiveRoot ξ n) :
    omegaElement K n * major n ξ = (n : K) • omegaElement K n := by
  rw [dynkin_major hn,factor_eq hn hξ]

end
end CommutingLifts.LieVertices.Kly
