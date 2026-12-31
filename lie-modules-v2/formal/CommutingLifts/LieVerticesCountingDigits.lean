module
public import CommutingLifts.LieVerticesCountingNumbers
public import CommutingLifts.LieVerticesCountingProducts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.Indexes

/-!
# Sylow actions in arbitrary degree via the base-p digits
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Counting
noncomputable section

open Finset Flags.Partition Flags.Flat Flags.Flat.Shift
open scoped Classical

open Dynkin

def digitCount (p n b : ℕ) :=
  ∏ i : Fin (p.digits n).length, primeCount p i.val b ^ (p.digits n).get i

/-- One copy of the i-th prime-power block for each unit of the i-th digit. -/
abbrev Places (p n : ℕ) :=
  Σ i : Fin (p.digits n).length, Fin ((p.digits n).get i)

theorem places_card (p n : ℕ) :
    Nat.card (Places p n) = (p.digits n).sum := by
  rw [Places, Nat.card_sigma]
  simp_rw [Nat.card_fin]
  rw [← Fin.sum_ofFn,List.ofFn_get]

theorem places_sum (p n : ℕ) : (∑ j : Places p n, p^j.1.val) = n := by
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h := Nat.eq_mapIdx_digits_sum p n
  rw [List.mapIdx_eq_ofFn, Fin.sum_ofFn] at h
  exact h

theorem places_valuation (p n : ℕ) [hp : Fact p.Prime] :
    (∑ j : Places p n, (p ^ j.1.val).factorial.factorization p) =
      n.factorial.factorization p := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt)
  have hs : (∑ _ : Places p n, (1 : ℕ)) = (p.digits n).sum := by
    rw [← places_card, Nat.card_eq_fintype_card,sum_const,card_univ,smul_eq_mul,mul_one]
  apply Nat.add_right_cancel (m := (p.digits n).sum)
  rw [Nat.sub_one_mul_factorization_factorial hp.out,
    Nat.sub_add_cancel (Nat.digit_sum_le p n),mul_sum,← hs,← sum_add_distrib]
  refine Eq.trans ?_ (places_sum p n)
  apply sum_congr rfl
  intro j _
  rw [power_factorization,Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]

theorem digit_product (p n b : ℕ) [hp : Fact p.Prime] (P : Sylow p (Sn n)) :
    actionCount p b P (Letter n) = digitCount p n b := by
  let S (j : Places p n) : Sylow p (Sn (p^j.1.val)) := Classical.choice inferInstance
  let G := fun j => ↥(S j)
  let X := fun j : Places p n => Letter (p^j.1.val)
  have hx : (∑ j, Nat.card (X j)) = n := by
    simp only [X,letter_card,places_sum]
  have hg : (∏ j, Nat.card (G j)) = p ^ n.factorial.factorization p := by
    have hcard (j : Places p n) :
        Nat.card (G j) = p ^ (p^j.1.val).factorial.factorization p := sylow_size (S j)
    rw [prod_congr rfl (fun j _ => hcard j)]
    rw [prod_pow_eq_pow_sum,places_valuation]
  rw [ProductAction.sylow_product hx hg P b]
  have hc (j : Places p n) :
      actionCount p b (G j) (X j) = primeCount p j.1.val b :=
    sylow_prime_count p j.1.val b (S j)
  rw [prod_congr rfl (fun j _ => hc j)]
  rw [Fintype.prod_sigma]
  simp only [prod_const,card_univ,Fintype.card_fin,digitCount]

end
end CommutingLifts.LieVertices.Counting
