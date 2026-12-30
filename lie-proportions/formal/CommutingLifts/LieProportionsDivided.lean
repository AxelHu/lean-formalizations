module
public import CommutingLifts.LieProportionsCocycles

/-!
# An integral generator of the cocycle space and the endpoint obstructions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Cocycle

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Integer division takes place before passage to the field. -/
def divided (K : Type*) [Field K] (p a i : ℕ) : K :=
  (((p^(a+1)).choose i / p : ℕ) : K)

omit [Fact (Nat.Prime p)] [CharP K p] in
theorem divided_symm (a i : ℕ) (hi : i ≤ p^(a+1)) :
    divided K p a (p^(a+1) - i) = divided K p a i := by
  rw [divided, Nat.choose_symm hi]
  rfl

omit [CharP K p] in
theorem divided_closed (a : ℕ) : Closed (p^(a+1)) (divided K p a) := by
  intro i j hi hij hj
  have hp : p.Prime := Fact.out
  have hj₀ := hp.dvd_choose_pow (by omega : j ≠ 0) hj.ne
  have hi₀ := hp.dvd_choose_pow hi.ne' (by omega : i ≠ p^(a+1))
  unfold divided
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  congr 1
  apply Nat.mul_left_cancel hp.pos
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hj₀, Nat.mul_div_cancel' hi₀,
    Nat.choose_mul hij]

theorem divided_at (a : ℕ) :
    divided K p a (p^a) = (-1:K) ^ (p^a-1) := by
  have hp : p.Prime := Fact.out
  have ha : 0 < p^a := Nat.pow_pos hp.pos
  have hb : 0 < p^(a+1) := Nat.pow_pos hp.pos
  have h : p^a < p^(a+1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right ha hp.one_lt
  have e := Nat.add_one_mul_choose_eq (p^(a+1)-1) (p^a-1)
  rw [Nat.sub_add_cancel hb, Nat.sub_add_cancel ha] at e
  have eq : (p^(a+1)).choose (p^a) = p * (p^(a+1)-1).choose (p^a-1) := by
    apply Nat.mul_left_cancel ha
    rw [← mul_assoc, ← pow_succ, e, mul_comm]
  rw [divided, eq, Nat.mul_div_cancel_left _ hp.pos, pascal ⟨a+1, rfl⟩ _ (by omega)]

theorem divided_ne (a : ℕ) : divided K p a (p^a) ≠ 0 := by
  rw [divided_at]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem Closed.multiple {a : ℕ} {c : ℕ → K} (hc : Closed (p^(a+1)) c) :
    ∃ s : K, ∀ i, 0 < i → i < p^(a+1) → c i = s * divided K p a i := by
  let s := c (p^a) / divided K p a (p^a)
  have he : c (p^a) - s * divided K p a (p^a) = 0 := by
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (divided_ne a)).symm
  refine ⟨s, fun i hi hu => ?_⟩
  exact sub_eq_zero.mp ((hc.submul (divided_closed a) s).unique he i hi hu)

theorem no_linear (a : ℕ) : divided K p (a+1) 1 = 0 := by
  rw [divided, Nat.choose_one_right, Nat.pow_succ', Nat.mul_div_cancel_left _
    (Fact.out : Nat.Prime p).pos]
  exact (CharP.cast_eq_zero_iff K p _).mpr (dvd_pow_self _ (by omega))

theorem no_last (a : ℕ) : divided K p (a+1) (p^(a+1+1)-1) = 0 := by
  rw [divided_symm _ 1 (Nat.pow_pos (Fact.out : Nat.Prime p).pos), no_linear]

theorem characteristic_two [CharP K 2] {c : ℕ → K} {a : ℕ}
    (hc : Closed (2^(a+1)) c) (hm : c (2^(a+1)/2) = 0) (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < 2^(a+1)) : c i = 0 := by
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)] at hm
  exact hc.unique hm i h₀ h₁

theorem prime_case {c : ℕ → K} (hc : Closed p c) (hc₁ : c 1 = 0) (i : ℕ)
    (h₀ : 0 < i) (h₁ : i < p) : c i = 0 := by
  have h := hc.first ⟨1, (pow_one _).symm⟩ i h₀ h₁
  rw [hc₁, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right
    (fun e => Nat.not_dvd_of_pos_of_lt h₀ h₁ ((CharP.cast_eq_zero_iff K p i).mp e))

end Cocycle

end LieProportions

end
end CommutingLifts
