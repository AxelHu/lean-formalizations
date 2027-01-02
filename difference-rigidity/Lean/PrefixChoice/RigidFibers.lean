module
public import PrefixChoice.RigidCovariance

/-!
# One resampling step with a possibly inaccurate local history
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Posterior

variable {K I A B C : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]


/-- The full retained list has hidden value i after conditioning on c.
Given i, the history and the new array are drawn independently.
The mixing law at a zero-mass c can be chosen arbitrarily. -/
structure Fiber (K I A B : Type) [Field K] [LinearOrder K]
    [Fintype I] [Fintype A] [Fintype B] where
  mass : K
  pos : 0 ≤ mass
  weight : I → K
  prob : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  old : I → A → K
  draw : I → B → K
  draws : ∀ i b, 0 ≤ draw i b
  normalized : ∀ i, ∑ b, draw i b = 1

namespace Fiber

variable (T : Fiber K I A B)
def before (a : A) := T.mass * mix T.weight T.old a
def after (a : A) (b : B) := T.mass * joint T.weight T.old T.draw a b
def localStep (b : B) := mix T.weight T.draw b
def square := T.mass * ((∑ i, T.weight i * variation T.weight T.old i ^ 2) +
    ∑ i, T.weight i * variation T.weight T.draw i ^ 2)

omit [IsStrictOrderedRing K] in
theorem mass_draw : ∑ b, T.localStep b = 1 := by
  unfold localStep mix
  rw [sum_comm]
  simp only [← mul_sum,T.normalized,mul_one,T.total]

theorem mass_pos (b : B) : 0 ≤ T.localStep b :=
  sum_nonneg fun i _ => mul_nonneg (T.prob i) (T.draws i b)

theorem from_local :
    2 * (∑ a, ∑ b, |T.after a b - T.before a * T.localStep b|) ≤ T.square := by
  have hb := mul_le_mul_of_nonneg_left
    (bound_square T.weight T.total T.prob T.old T.draw) T.pos
  unfold after before localStep square
  simp_rw [mul_assoc T.mass,← mul_sub,abs_mul T.mass,abs_of_nonneg T.pos,← mul_sum]
  rwa [mul_left_comm]

theorem propagated (u : A → K) :
    2 * (∑ a, ∑ b, |T.after a b - u a * T.localStep b|) ≤
      T.square + 2 * ∑ a, |T.before a - u a| := by
  have ht (a : A) (b : B) :
      |T.after a b - u a * T.localStep b| ≤
        |T.after a b - T.before a * T.localStep b| +
          |T.before a - u a| * T.localStep b := by
    have h := abs_sub_le (T.after a b) (T.before a * T.localStep b) (u a * T.localStep b)
    rwa [← sub_mul,abs_mul,abs_of_nonneg (T.mass_pos b)] at h
  have hs := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => ht a b
  simp only [sum_add_distrib,← mul_sum,T.mass_draw,mul_one] at hs
  linarith only [T.from_local,hs]

end Fiber

end Posterior

end PrefixChoice.Rigid
