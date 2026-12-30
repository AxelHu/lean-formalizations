module
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous additive cocycles of prime-power degree in coefficient form
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Cocycle

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Coefficients of the mixed monomials in the additive two-cocycle equation.
    Only indices strictly between zero and n are used. -/
def Closed (n : ℕ) (c : ℕ → K) : Prop :=
  ∀ i j : ℕ, 0 < i → i ≤ j → j < n →
    c j * j.choose i = c i * (n-i).choose (j-i)

theorem Closed.submul {n : ℕ} {c d : ℕ → K} (hc : Closed n c) (hd : Closed n d)
    (s : K) : Closed n (fun i => c i - s * d i) := by
  intro i j hi hij hj
  rw [sub_mul, sub_mul, mul_assoc, mul_assoc, hc i j hi hij hj, hd i j hi hij hj]

theorem pascal {n : ℕ} (hn : ∃ a, n = p^a) (i : ℕ) (hi : i < n) :
    ((n-1).choose i : K) = (-1:K) ^ i := by
  obtain ⟨a,rfl⟩ := hn
  induction i with
  | zero => simp
  | succ i ih =>
    have hp : p.Prime := Fact.out
    have e : ((p^a).choose (i+1) : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr (hp.dvd_choose_pow (by omega) hi.ne)
    have hn : 0 < p^a := Nat.pow_pos hp.pos
    conv_lhs at e => arg 1; rw [← Nat.sub_add_cancel hn, Nat.choose_succ_succ']
    rw [Nat.cast_add, ih (by omega)] at e
    rw [pow_succ, mul_neg_one]
    exact eq_neg_of_add_eq_zero_right e

theorem Closed.first {n : ℕ} {c : ℕ → K} (hc : Closed n c) (hn : ∃ a, n = p^a)
    (i : ℕ) (hi : 0 < i) (hu : i < n) :
    c i * i = c 1 * (-1:K)^(i-1) := by
  simpa only [Nat.choose_one_right, pascal hn _ (by omega : i-1 < n)] using
    hc 1 i (by decide) hi hu

theorem Closed.first_zero {n : ℕ} {c : ℕ → K} (hc : Closed n c)
    (hn : ∃ a, n = p^a) (hp : p < n) : c 1 = 0 := by
  have h := hc.first hn p (Fact.out : Nat.Prime p).pos hp
  rw [CharP.cast_eq_zero K p, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem Closed.descend {n : ℕ} {c : ℕ → K} (hc : Closed (p*n) c) :
    Closed n (fun i => c (p*i)) := by
  intro i j hi hij hj
  have hp := (Fact.out : Nat.Prime p).pos
  have h := hc (p*i) (p*j) (Nat.mul_pos hp hi) (Nat.mul_le_mul_left p hij)
    (Nat.mul_lt_mul_of_pos_left hj hp)
  have lucas (a b : ℕ) : ((p*a).choose (p*b) : K) = (a.choose b : K) :=
    (CharP.natCast_eq_natCast K p).mpr Choose.choose_mul_mul_modEq_choose_nat
  rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, lucas, lucas] at h
  exact h

/-- Vanishing at one specified coefficient kills all coefficients at once. -/
theorem Closed.unique {a : ℕ} {c : ℕ → K} (hc : Closed (p^(a+1)) c)
    (hz : c (p^a) = 0) (i : ℕ) (hi : 0 < i) (hu : i < p^(a+1)) : c i = 0 := by
  induction a generalizing c i with
  | zero =>
    rw [pow_zero] at hz
    have h := hc.first ⟨_,rfl⟩ i hi hu
    rw [hz, zero_mul] at h
    rw [zero_add, pow_one] at hu
    exact (mul_eq_zero.mp h).resolve_right
      (fun e => Nat.not_dvd_of_pos_of_lt hi hu ((CharP.cast_eq_zero_iff K p i).mp e))
  | succ a ih =>
    have hp := (Fact.out : Nat.Prime p)
    by_cases h : p ∣ i
    · obtain ⟨j,rfl⟩ := h
      rw [Nat.pow_succ'] at hc hu
      rw [Nat.pow_succ'] at hz
      exact ih hc.descend hz j (Nat.pos_of_mul_pos_left hi)
        ((Nat.mul_lt_mul_left hp.pos).mp hu)
    · have hp' : p < p^(a+1+1) := by
        rw [Nat.pow_succ']
        exact lt_mul_of_one_lt_right hp.pos (Nat.one_lt_pow (by omega) hp.one_lt)
      have h₀ := hc.first_zero ⟨_, rfl⟩ hp'
      have he := hc.first ⟨_, rfl⟩ i hi hu
      rw [h₀, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_right (fun e => h ((CharP.cast_eq_zero_iff K p i).mp e))

end Cocycle

end LieProportions

end
end CommutingLifts
