module

public import CommutingLifts.LieVerticesHigherGlobal

/-!
# Extracting the first positive-degree term of the untwisted integral law
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Higher
noncomputable section

open Finset Module Cohomology
open scoped Classical

namespace Series

open PowerSeries

theorem constant_P (p a : ℕ) :
    constantCoeff (P p a) = (p : ℚ)^(a.choose 2) := by
  induction a with
  | zero => simp [P_zero]
  | succ a h =>
    rw [P_step,map_mul,h,factor,map_add,map_mul,constantCoeff_X,zero_mul,add_zero,
      map_natCast,Nat.cast_pow,Nat.choose_succ_succ,Nat.choose_one_right,pow_add]

def count (p a : ℕ) := if a = 0 then 0 else p^(a.choose 2)

variable {R G A : Type} [CommRing R] [Group G] [AddCommGroup A] [Module R A]
    {ρ : Rep R G A} {p a : ℕ} {q : R}

theorem first_count (l : Plain ρ p (a+1) q) : l.f 0 = count p (a+1) := by
  have h := congrArg constantCoeff l.first
  rw [map_add,map_mul,map_add,map_one,constantCoeff_X,add_zero,one_mul,
    ← coeff_zero_eq_constantCoeff_apply,read,map_natCast,constant_P] at h
  simp only [ite_eq_right (Nat.succ_ne_zero a),Nat.cast_zero,add_zero] at h
  simp only [count,ite_eq_right (Nat.succ_ne_zero a)]
  exact_mod_cast h

def first_iso (l : Plain ρ p (a+1) q) :
    GroupH ρ 1 ≃ₗ[R] (Fin (count p (a+1)) → Reduction (p : R) R) := by
  have he := read_positive l.g 0
  rw [(plain_series l).2,map_zero] at he
  have hz : l.g 0 = 0 := by exact_mod_cast he.symm
  exact (l.profile.positive 0).trans
    ((Powers.adjust _ _ (first_count l) hz).trans LinearEquiv.prodUnique)

end Series

end
end CommutingLifts.LieVertices.Higher
