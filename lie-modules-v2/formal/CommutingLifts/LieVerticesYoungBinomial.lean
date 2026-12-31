module

public import CommutingLifts.LieVerticesYoungTensorCoeffs
public import Mathlib.Data.Nat.Choose.Lucas

/-!
# Binomial coefficients in the coproduct and the single-letter criterion
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Young
noncomputable section

open Word Finset Module
open scoped Classical TensorProduct

variable {A K : Type} [Field K] {m p : ℕ}

theorem delta_power {u : W K A} (hu : u ∈ primitives K A) (m : ℕ) :
    delta (u ^ m) =
      ∑ i ∈ range (m+1), (m.choose i : K) • ((u ^ i) ⊗ₜ[K] (u ^ (m-i))) := by
  have h : Commute (u ⊗ₜ[K] (1 : W K A)) ((1 : W K A) ⊗ₜ[K] u) := by
    rw [Commute,SemiconjBy,Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [map_pow,(prim_iff _).mp hu,h.add_pow]
  apply sum_congr rfl
  intro i _
  rw [Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_pow,one_pow,one_pow,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul']

theorem power_entry (x : A) (m i : ℕ) (hi : i ≤ m) :
    entry (List.replicate i x) (List.replicate (m-i) x) (delta (X K x ^ m)) = m.choose i := by
  rw [delta_power (prim_X _),map_sum,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp only [map_smul,entry_pair,power_at,ite_true,mul_one,smul_eq_mul]
  intro j _ hj
  rw [map_smul,entry_pair,power_at,ite_eq_right hj,zero_mul,smul_zero]

theorem interior_zero (x : A) (h : X K x ^ m ∈ primitives K A)
    (i : ℕ) (hi : i ∈ Icc 1 (m-1)) : (m.choose i : K) = 0 := by
  rw [mem_Icc] at hi
  have hn (s : ℕ) (hs : 0 < s) : [] ≠ List.replicate s x := by
    intro e
    have := congrArg List.length e
    simp only [List.length_nil,List.length_replicate] at this
    omega
  rw [← power_entry x m i (by omega),(prim_coeffs _).mp h,ite_eq_right (hn _ (by omega)),
    ite_eq_right (hn _ (by omega)),mul_zero,zero_mul,add_zero]

theorem prim_power {u : W K A} (hu : u ∈ primitives K A) (hm : 0 < m)
    (hz : ∀ i, i ≠ 0 → i ≠ m → (m.choose i : K) = 0) :
    u ^ m ∈ primitives K A := by
  rw [prim_iff,delta_power hu]
  have hs : ({m,0} : Finset ℕ) ⊆ range (m+1) := by
    intro i hi
    rw [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  rw [← sum_subset hs]
  · rw [sum_pair hm.ne',Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,one_smul,
      one_smul,pow_zero,tsub_self,pow_zero,tsub_zero]
  intro i _ hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  rw [hz i hi.2 hi.1,zero_smul]

theorem prim_p_power [Fact p.Prime] [CharP K p] {u : W K A}
    (hu : u ∈ primitives K A) (j : ℕ) : u ^ p ^ j ∈ primitives K A := by
  have hp : p.Prime := Fact.out
  exact prim_power hu (pow_pos hp.pos _) fun i hi hj =>
    (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_choose_pow hi hj)

theorem X_modular [Fact p.Prime] [CharP K p] (x : A) (hm : 0 < m) :
    X K x ^ m ∈ primitives K A ↔ ∃ j : ℕ, m = p ^ j := by
  constructor
  · intro h
    refine ⟨_,Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hm ?_⟩
    exact fun i hi => Nat.modEq_zero_iff_dvd.mpr <|
      (CharP.cast_eq_zero_iff K p _).mp (interior_zero x h i hi)
  rintro ⟨j,rfl⟩
  exact prim_p_power (prim_X x) j

theorem X_charZero [CharZero K] (x : A) (hm : 0 < m) :
    X K x ^ m ∈ primitives K A ↔ m = 1 := by
  constructor
  · intro h
    by_contra hne
    have he := interior_zero x h 1 (mem_Icc.mpr (by omega))
    rw [Nat.choose_one_right,Nat.cast_eq_zero] at he
    omega
  rintro rfl
  rw [pow_one]
  exact prim_X x

end
end CommutingLifts.LieVertices.Young
