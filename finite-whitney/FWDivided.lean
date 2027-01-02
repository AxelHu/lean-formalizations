import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- Repeated roots are kept. -/
def rootPoly (S : Multiset ℝ) : ℝ[X] :=
  (S.map (fun x => X - C x)).prod

@[simp] lemma rootPoly_zero : rootPoly 0 = 1 := by simp [rootPoly]
@[simp] lemma rootPoly_cons (x : ℝ) (S : Multiset ℝ) :
    rootPoly (x ::ₘ S) = (X - C x) * rootPoly S := by simp [rootPoly]

lemma rootPoly_add (S T : Multiset ℝ) :
    rootPoly (S + T) = rootPoly S * rootPoly T := by
  simp [rootPoly, Multiset.map_add]

theorem rootPoly_monic (S : Multiset ℝ) : (rootPoly S).Monic := by
  induction S using Multiset.induction_on with
  | empty => rw [rootPoly_zero]; exact monic_one
  | cons x S ih => rw [rootPoly_cons]; exact (monic_X_sub_C x).mul ih

@[simp] theorem rootPoly_degree (S : Multiset ℝ) :
    (rootPoly S).degree = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih => rw [rootPoly_cons, degree_mul, degree_X_sub_C, ih,
                         Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

@[simp] theorem rootPoly_natDegree (S : Multiset ℝ) :
    (rootPoly S).natDegree = S.card := by
  have h := rootPoly_degree S
  rw [degree_eq_natDegree (rootPoly_monic S).ne_zero] at h
  exact_mod_cast h

/-- Symmetric Hermite divided difference, defined by the coefficient of
the highest possible power in the interpolation remainder. Empty input
gives zero, by reduction modulo the unit polynomial. -/
def divided (T : Multiset ℝ) (P : ℝ[X]) : ℝ :=
  (P %ₘ rootPoly T).coeff (T.card - 1)

@[simp] theorem divided_empty (P : ℝ[X]) : divided 0 P = 0 := by simp [divided]

@[simp] theorem divided_single (x : ℝ) (P : ℝ[X]) :
    divided (x ::ₘ 0) P = P.eval x := by
  rw [divided, rootPoly_cons, rootPoly_zero, mul_one, modByMonic_X_sub_C_eq_C_eval]
  simp

lemma divided_add (T : Multiset ℝ) (P Q : ℝ[X]) :
    divided T (P + Q) = divided T P + divided T Q := by
  simp [divided, add_modByMonic]

lemma divided_sub (T : Multiset ℝ) (P Q : ℝ[X]) :
    divided T (P - Q) = divided T P - divided T Q := by
  simp [divided, sub_modByMonic]

lemma divided_constant_mul (T : Multiset ℝ) (a : ℝ) (P : ℝ[X]) :
    divided T (C a * P) = a * divided T P := by
  have hr := degree_modByMonic_lt P (rootPoly_monic T)
  have h : (C a * P) %ₘ rootPoly T = C a * (P %ₘ rootPoly T) := by
    apply (div_modByMonic_unique (C a * (P /ₘ rootPoly T)) _ (rootPoly_monic T) _).2
    constructor
    · linear_combination (C a) * modByMonic_add_div P (rootPoly T)
    · exact (degree_mul_le_of_le degree_C_le le_rfl).trans_lt (by simpa using hr)
  rw [divided, h, coeff_C_mul, divided]

/-- Cancelling one occurrence works even when the argument is repeated. -/
theorem divided_cancel (T : Multiset ℝ) (x : ℝ) (P : ℝ[X]) :
    divided (x ::ₘ T) ((X - C x) * P) = divided T P := by
  have hr := degree_modByMonic_lt P (rootPoly_monic T)
  have h : ((X - C x) * P) %ₘ rootPoly (x ::ₘ T) = (X - C x) * (P %ₘ rootPoly T) := by
    apply (div_modByMonic_unique (P /ₘ rootPoly T) _ (rootPoly_monic _) _).2
    constructor
    · rw [rootPoly_cons, mul_assoc, ← mul_add, modByMonic_add_div]
    · rw [rootPoly_cons, degree_mul, degree_mul, degree_X_sub_C]
      exact WithBot.add_lt_add_left (by simp) hr
  rw [divided, h, Multiset.card_cons, Nat.add_sub_cancel]
  rw [rootPoly_degree] at hr
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_eq_zero_of_degree_lt hr, mul_zero, sub_zero]
  cases T using Multiset.induction_on with
  | empty => simp [divided]
  | cons y T => simp [divided, coeff_X_mul]

theorem divided_step (T : Multiset ℝ) (x z : ℝ) (P : ℝ[X]) :
    divided (x ::ₘ T) ((X - C z) * P) =
      (x - z) * divided (x ::ₘ T) P + divided T P := by
  rw [show (X - C z) * P = C (x - z) * P + (X - C x) * P by rw [map_sub]; ring,
    divided_add, divided_constant_mul, divided_cancel]


theorem divided_cancel_all (T S : Multiset ℝ) (P : ℝ[X]) :
    divided (S + T) (rootPoly S * P) = divided T P := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih => rw [Multiset.cons_add, rootPoly_cons, mul_assoc, divided_cancel, ih]

/-- Delete any submultiset of the roots. This identity does not
require that the evaluation point be different from those roots. -/
theorem divided_at_extra (T S : Multiset ℝ) (x : ℝ) (P : ℝ[X]) :
    divided (x ::ₘ (T + S)) (rootPoly T * P) = divided (x ::ₘ S) P := by
  rw [← Multiset.add_cons, divided_cancel_all]

def allDist (x : ℝ) (S : Multiset ℝ) : ℝ := (S.map fun z => |x - z|).prod

@[simp] theorem allDist_cons (x z : ℝ) (S : Multiset ℝ) :
    allDist x (z ::ₘ S) = |x - z| * allDist x S := by simp [allDist]

@[simp] theorem allDist_empty (x : ℝ) : allDist x 0 = 1 := by simp [allDist]

theorem allDist_nonneg (x : ℝ) (S : Multiset ℝ) : 0 ≤ allDist x S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => rw [allDist_cons]; exact mul_nonneg (abs_nonneg _) ih

theorem abs_eval_rootPoly (x : ℝ) (S : Multiset ℝ) :
    |(rootPoly S).eval x| = allDist x S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih => rw [rootPoly_cons, eval_mul, abs_mul, ih, eval_sub, eval_X, eval_C, allDist_cons]

theorem divided_lower (T S : Multiset ℝ) (x : ℝ) (P : ℝ[X]) :
    |divided (x ::ₘ T) (rootPoly (T + S) * P)| = allDist x S * |P.eval x| := by
  rw [rootPoly_add, mul_assoc]
  have h : divided (x ::ₘ T) (rootPoly T * (rootPoly S * P)) = (rootPoly S * P).eval x := by
    simpa only [add_zero, divided_single] using divided_at_extra T 0 x (rootPoly S * P)
  rw [h, eval_mul, abs_mul, abs_eval_rootPoly]

lemma divided_vanish (T : Multiset ℝ) (x : ℝ) (P : ℝ[X]) :
    divided (x ::ₘ T) (rootPoly T * P) = P.eval x := by
  simpa only [add_zero, divided_single] using divided_at_extra T 0 x P


end FiniteWhitney
