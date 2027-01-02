import FWTrim
import Mathlib.Tactic.FieldSimp

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- Price of a list when distances below r are replaced by r. -/
def raised (a r : ℝ) (S : Multiset ℝ) : ℝ :=
  (S.map fun z => max r |a-z|).prod

@[simp] theorem raised_cons (z a r : ℝ) (S : Multiset ℝ) :
    raised a r (z ::ₘ S) = max r |a-z| * raised a r S := by simp [raised]

@[simp] theorem raised_empty (a r : ℝ) : raised a r 0 = 1 := by simp [raised]

theorem raised_add (a r : ℝ) (S T : Multiset ℝ) :
    raised a r (S+T) = raised a r S * raised a r T := by
  simp [raised, Multiset.map_add]

theorem raised_min {r : ℝ} (hr : 0 ≤ r) (a : ℝ) (S : Multiset ℝ) :
    r^S.card ≤ raised a r S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    rw [raised_cons, Multiset.card_cons, pow_succ']
    exact mul_le_mul (le_max_left ..) ih (pow_nonneg hr _) (le_max_of_le_left hr)

theorem raised_actual {a r : ℝ} {S : Multiset ℝ} (hf : ∀ z ∈ S, r ≤ |a-z|) :
    raised a r S = allDist a S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    rw [raised_cons, allDist_cons, max_eq_right (hf z (Multiset.mem_cons_self ..)),
      ih (fun k hk => hf k (Multiset.mem_cons.mpr (.inr hk)))]

theorem raised_bounds {a r y : ℝ} (hy : |y-a| ≤ r) (S : Multiset ℝ) :
    allDist y S ≤ 2^S.card * raised a r S := by
  have hr := (abs_nonneg (y-a)).trans hy
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    have hz : |y-z| ≤ 2 * max r |a-z| := by
      have h := abs_add_le (y-a) (a-z)
      rw [sub_add_sub_cancel] at h
      linarith [le_max_left r |a-z|, le_max_right r |a-z|]
    rw [Multiset.card_cons, pow_succ', raised_cons, allDist_cons, mul_mul_mul_comm]
    exact mul_le_mul hz ih (allDist_nonneg y _) (mul_nonneg (by norm_num)
      (le_max_of_le_left hr))

theorem raised_after_delete {a r y : ℝ} (hy : |y-a| ≤ r) {S T R : Multiset ℝ}
    (he : T + R = S) :
    r^T.card * allDist y R ≤ 2^R.card * raised a r S := by
  have hr := (abs_nonneg (y-a)).trans hy
  rw [← he, raised_add, ← mul_assoc, mul_comm ((2:ℝ)^_) (raised a r T), mul_assoc]
  exact mul_le_mul (raised_min hr a T) (raised_bounds hy R) (allDist_nonneg y R)
    ((pow_nonneg hr _).trans (raised_min hr a T))

theorem raised_replicate (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (S : Multiset ℝ) :
    raised a r (Multiset.replicate k a + S) = r^k * raised a r S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, raised_cons, ih,
      sub_self, abs_zero, max_eq_left hr, pow_succ', mul_assoc]

end FiniteWhitney
