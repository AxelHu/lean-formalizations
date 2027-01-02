module
public import PrefixChoice.RigidRootLaw
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

/-!
# The first-order error of a mixture of posterior products
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Posterior

variable {K I A B C : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]


def mix (p : I → K) (f : I → A → K) (a : A) := ∑ i, p i * f i a

def joint (p : I → K) (f : I → A → K) (g : I → B → K) (a : A) (b : B) :=
  ∑ i, p i * f i a * g i b

def variation (p : I → K) (f : I → A → K) (i : I) :=
  ∑ a, |f i a - mix p f a|

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype A] [Fintype B] in
theorem covariance (p : I → K) (hp : ∑ i, p i = 1) (f : I → A → K)
    (g : I → B → K) (a : A) (b : B) :
    joint p f g a b - mix p f a * mix p g b =
    ∑ i, p i * (f i a - mix p f a) * (g i b - mix p g b) := by
  have hn : ∑ i, p i * (f i a - mix p f a) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
    exact sub_self _
  conv_rhs =>
    enter [2,i]
    rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,hn,zero_mul,sub_zero]
  simp only [mul_sub,sub_mul,sum_sub_distrib,joint]
  rw [sub_right_inj]
  conv_rhs =>
    enter [2,i]
    rw [mul_right_comm]
  rw [← sum_mul,mul_comm]
  rfl

theorem bound (p : I → K) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (f : I → A → K) (g : I → B → K) :
    (∑ a, ∑ b, |joint p f g a b - mix p f a * mix p g b|) ≤
      ∑ i, p i * variation p f i * variation p g i := by
  simp_rw [covariance p hp]
  refine le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    abs_sum_le_sum_abs _ _) ?_
  have hpp : ∀ i, |p i| = p i := fun i => abs_of_nonneg (hn i)
  simp_rw [abs_mul,hpp]
  conv_lhs =>
    enter [2,a]
    rw [sum_comm]
  rw [sum_comm]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  unfold variation
  simp only [← sum_mul,← mul_sum]

/-- A sum of two conditional squared errors controls the marginal replacement. -/
theorem bound_square (p : I → K) (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (f : I → A → K) (g : I → B → K) :
    2 * (∑ a, ∑ b, |joint p f g a b - mix p f a * mix p g b|) ≤
      (∑ i, p i * variation p f i ^ 2) + ∑ i, p i * variation p g i ^ 2 := by
  refine (mul_le_mul_of_nonneg_left (bound p hp hn f g) (by norm_num)).trans ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := mul_nonneg (hn i) (sq_nonneg (variation p f i - variation p g i))
  linarith

end Posterior

end PrefixChoice.Rigid
