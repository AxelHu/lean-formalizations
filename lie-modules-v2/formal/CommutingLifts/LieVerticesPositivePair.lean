module
public import CommutingLifts.LieVerticesPositiveTwist

/-!
# Closed coefficients in rank two in every positive degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Smith Dynkin Higher Higher.PrimeLine
namespace LieLattice

variable {p n : ℕ} [hp : Fact p.Prime]
attribute [local instance] MapLift.tower

open PowerSeries
namespace RankProfile
open Higher.Series

open Flags.Flat.Shift Counting

variable {G : Type} [Group G] [Fintype G]

def firstColumn (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0

def secondColumn (p n : ℕ) : ℕ := n/2 + if n%2 = 1 then p else 0

theorem two_product (p : ℕ) :
    P p 2 = ((p : PS) + X * Higher.Series.geometric) * Higher.Series.geometric := by
  rw [P_step,P_one,factor,pow_one]

theorem two_numerator (p : ℕ) [h : Fact p.Prime] :
    (1-X) * P p 2 - (Higher.Series.size p 1 : PS) = Higher.Series.geometric := by
  have hs : (Higher.Series.size p 1 : PS) = (p : PS) - 1 := by
    rw [Higher.Series.size,prod_range_one,zero_add,pow_one,
      Nat.cast_sub h.out.one_le,Nat.cast_one]
  rw [hs,two_product,mul_left_comm,geometric_mul,mul_one,sub_sub_eq_add_sub,
    add_right_comm,add_assoc,add_sub_cancel_left]
  exact geometric_add

theorem two_coeff (p n : ℕ) :
    coeff n (P p 2) = ((p+n : ℕ) : ℚ) := by
  have hg : gen (fun _ => 1) = Higher.Series.geometric := by
    apply PowerSeries.ext
    intro i
    rw [Higher.Series.read,geometric_coeff,Nat.cast_one]
  have he := prev_eq (fun _ => 1)
  rw [hg] at he
  rw [two_product,add_mul,← he,map_add,coeff_natCast_mul,geometric_coeff,mul_one,
    Higher.Series.read,prev,sum_const,card_range,smul_eq_mul,mul_one,Nat.cast_add]

theorem even_first : (1+X) * gen firstColumn = Higher.Series.geometric := by
  rw [add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add,geometric_coeff]
  cases n with
  | zero => rw [coeff_zero_X_mul,Higher.Series.read]; simp [firstColumn]
  | succ n =>
    rw [coeff_succ_X_mul,Higher.Series.read,Higher.Series.read]
    by_cases h : n % 2 = 0
    · simp [firstColumn,h,show (n+1)%2 ≠ 0 by omega]
    simp [firstColumn,h,show (n+1)%2 = 0 by omega]

theorem consecutive (p n : ℕ) :
    secondColumn p (n+1) + secondColumn p n = p+n := by
  unfold secondColumn
  split_ifs <;> omega

theorem weighted_second (p : ℕ) :
    (1+X) * gen (secondColumn p) = X * P p 2 := by
  rw [add_mul,one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add]
  cases n with
  | zero => rw [coeff_zero_X_mul,coeff_zero_X_mul,Higher.Series.read]; simp [secondColumn]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,Higher.Series.read,Higher.Series.read,
      ← Nat.cast_add,consecutive,two_coeff]

theorem pair (p : ℕ) [Fact p.Prime] :
    positive firstColumn = pSeries p 1 ∧ positive (secondColumn p) = rootSeries p 1 := by
  constructor
  · rw [pSeries,two_numerator]
    exact recover _ even_first
  rw [rootSeries,recover _ (weighted_second p),pow_two,mul_assoc X X]

end RankProfile
end LieLattice

end LieVertices

end
end CommutingLifts
