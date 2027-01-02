module
public import PrefixChoice.RigidFibers

/-!
# The summed replacement error and deterministic observations
-/

@[expose] public noncomputable section
namespace PrefixChoice.Rigid
open Finset
open scoped Classical

namespace Posterior

variable {K I A B C : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype I] [Fintype A] [Fintype B] [Fintype C]


/-- The label c is the part of the retained list visible at one site. -/
def previous (T : C → Fiber K I A B) (u : C → A → K) :=
  ∑ c, ∑ a, |(T c).before a - u c a|

def later (T : C → Fiber K I A B) (u : C → A → K) :=
  ∑ c, ∑ a, ∑ b, |(T c).after a b - u c a * (T c).localStep b|

theorem replacement (T : C → Fiber K I A B) (u : C → A → K) :
    2 * later T u ≤ (∑ c, (T c).square) + 2 * previous T u := by
  have h := sum_le_sum (s := univ) fun c _ => (T c).propagated (u c)
  simpa only [sum_add_distrib,← mul_sum,later,previous] using h

/-- A function of the history, including future projections, costs no more. -/
def project (x : A → B) (w : A → K) (b : B) :=
  ∑ a, if x a = b then w a else 0

theorem contract (x : A → B) (w z : A → K) :
    (∑ b, |project x w b - project x z b|) ≤ ∑ a, |w a - z a| := by
  unfold project
  simp only [← sum_sub_distrib]
  refine le_trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  rw [sum_eq_single (x a)]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

variable {J : Type} [Fintype J]

theorem all_sites (T : J → C → Fiber K I A B) (u : J → C → A → K) :
    2 * ∑ j, later (T j) (u j) ≤ (∑ j, ∑ c, (T j c).square) +
        2 * ∑ j, previous (T j) (u j) := by
  have h := sum_le_sum (s := univ) fun j _ => replacement (T j) (u j)
  simpa only [sum_add_distrib,← mul_sum] using h

end Posterior

end PrefixChoice.Rigid
