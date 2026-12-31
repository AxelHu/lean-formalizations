import FlagMinor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr

noncomputable section
namespace FlagRecovery.Smooth
open Matrix Finset

variable {κ : Type*}

theorem prod_bound (f : κ → ℝ) (S : Finset κ) (K : ℝ)
    (hf : ∀ i, |f i| ≤ K) :
    |∏ i ∈ S, f i| ≤ K ^ S.card := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod (fun i _ => abs_nonneg (f i))
    (fun i _ => hf i)).trans (by simp)

theorem prod_error (f g : κ → ℝ) (S : Finset κ) {K δ : ℝ}
    (hK : 1 ≤ K) (hd : 0 ≤ δ) (hf : ∀ i, |f i| ≤ K) (hg : ∀ i, |g i| ≤ K)
    (he : ∀ i, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * K ^ S.card * δ := by
  classical
  have k : 0 ≤ K := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_succ, pow_succ]
    have h : f a * (∏ i ∈ s, f i) - g a * ∏ i ∈ s, g i =
        (f a - g a) * (∏ i ∈ s, f i) +
        g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul (he a) (prod_bound f s K hf) (abs_nonneg _) hd)
      (mul_le_mul (hg a) ih (abs_nonneg _) k)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ K ^ s.card * δ by positivity)]

def cost (κ : Type*) [Fintype κ] [DecidableEq κ] (K : ℝ) : ℝ :=
  Fintype.card (Equiv.Perm κ) * (Fintype.card κ * K ^ Fintype.card κ)

theorem det_error [Fintype κ] [DecidableEq κ] (P Q : Matrix κ κ ℝ) {K δ : ℝ}
    (hK : 1 ≤ K) (hd : 0 ≤ δ) (hp : ∀ i j, |P i j| ≤ K) (hq : ∀ i j, |Q i j| ≤ K)
    (he : ∀ i j, |P i j - Q i j| ≤ δ) :
    |P.det - Q.det| ≤ cost κ K * δ := by
  simp only [Matrix.det_apply', ← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hu (e : ℤˣ) : |((e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  refine (sum_le_sum (g := fun _ => (univ : Finset κ).card * K ^ (univ : Finset κ).card * δ)
    (fun σ _ => ?_)).trans ?_
  · rw [← mul_sub, abs_mul, hu, one_mul]
    exact prod_error (fun i => P (σ i) i) (fun i => Q (σ i) i) univ hK hd
      (fun i => hp _ _) (fun i => hq _ _) (fun i => he _ _)
  · simp [cost, mul_assoc]

end FlagRecovery.Smooth
