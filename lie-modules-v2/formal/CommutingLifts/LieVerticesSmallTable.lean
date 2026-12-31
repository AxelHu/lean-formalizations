module

public import CommutingLifts.LieVerticesSmallLabels

/-!
# Arithmetic of the exceptional rows

Write n = p^d m with p not dividing m. Index the positive-rank
rows by i = 0, ..., d − 1 in increasing quotient degree p^i m.
The first of these indices is the row of highest vertex rank.
-/

@[expose] public section

namespace CommutingLifts.LieVertices.Small
noncomputable section

open Finset Dynkin
open scoped Classical

open Actual

def table (p n d m : ℕ) : Prop :=
  (d = 1 ∧ (m = 1 ∨ m = 2 ∨ m = 3)) ∨
  (1 < d ∧ ((p = 2 ∧ n = 4) ∨ (p = 2 ∧ n = 8) ∨ (p = 3 ∧ n = 9)))

variable {p n d m i : ℕ}

theorem row_divisible (hi : 1 ≤ i) (p m : ℕ) : p ∣ p^i * m :=
  dvd_mul_of_dvd_left (dvd_pow_self p (Nat.ne_of_gt hi)) _

private theorem small_multiple (hp : Nat.Prime p) {t : ℕ} (ht : 1 ≤ t)
    (hd : p ∣ t) (hb : t ≤ 4) :
    (p = 2 ∧ t = 2) ∨ (p = 2 ∧ t = 4) ∨ (p = 3 ∧ t = 3) := by
  have hle := Nat.le_of_dvd ht hd
  have hlo := hp.two_le
  rcases show t = 2 ∨ t = 3 ∨ t = 4 by omega with rfl | rfl | rfl
  · exact .inl ⟨(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd,rfl⟩
  · exact .inr (.inr ⟨(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd,rfl⟩)
  · have h₂ := hp.dvd_of_dvd_pow (show p ∣ 2^2 from hd)
    exact .inr (.inl ⟨(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂,rfl⟩)

theorem table_iff (hp : Nat.Prime p) (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : n = p^d * m) :
    table p n d m ↔ m ≤ 3 ∧ ∀ i, 1 ≤ i → i < d → p^i * m < 5 := by
  by_cases he : d = 1
  · subst d
    simp only [table,lt_self_iff_false, false_and,or_false,true_and]
    constructor
    · exact fun h => ⟨by omega,fun i hi hi' => by omega⟩
    · intro h
      omega
  have h₂ : 1 ≤ d-1 := by omega
  let t := p^(d-1) * m
  have hpt : n = p * t := by
    rw [hn,show p^d = p * p^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd],mul_assoc]
  have ht : 1 ≤ t := Nat.mul_pos (pow_pos hp.pos _) hm
  constructor
  · rintro (⟨h,_⟩ | ⟨_,h⟩)
    · exact (he h).elim
    have hb : t ≤ 4 := by
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega
    have hle : 2 * m ≤ t := by
      apply Nat.mul_le_mul_right
      exact hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos h₂)
    refine ⟨by omega,fun i _ hi => ?_⟩
    have hmax : p^i * m ≤ t := Nat.mul_le_mul_right m
      (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  · rintro ⟨_,h⟩
    have hb : t < 5 := h (d-1) h₂ (by omega)
    have hs := small_multiple hp ht (row_divisible h₂ p m) (by omega)
    refine .inr ⟨by omega,?_⟩
    rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> omega

theorem label_table (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) (hn : n = p^d * m) :
    table p n d m ↔ Indecomposable (GroupRing K m) (lie K m) ∧
      ∀ i, 1 ≤ i → i < d → ¬HasProjective (lie K (p^i * m)) := by
  have hp : p.Prime := Fact.out
  rw [table_iff hp hd hm hn,indecomposable_of_not_dvd_iff K p hm hpm]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  refine imp_congr_right fun hi => imp_congr_right fun _ => ?_
  rw [has_projective_of_dvd_iff K p (Nat.mul_pos (pow_pos hp.pos _) hm) (row_divisible hi p m)]
  omega

end
end CommutingLifts.LieVertices.Small
