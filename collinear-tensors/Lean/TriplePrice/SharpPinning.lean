module
public import TriplePrice.PairedAnchors
public import Mathlib.Tactic.NormNum

/-!
# Numerical core of the sharp three-dimensional example

Two opposite anchors have lists x and the negative reversal of x. The
extra arrows read a primitive input vector and a primitive covector, so their
values u and v are at most the two extreme values x₂ and -x₀. This module
checks the supporting functional and computes the exact pinned defect.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile.Sharp
open TriplePrice.Pin

def three (a b c : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then a else if i = 1 then b else c

def support3 (x : Fin 3 → ℝ) := ∑ j, (1 : ℝ) * initialSum x j

theorem supports {a b c u v : ℝ} (hu : u ≤ c) (hv : v ≤ -a) :
    support3 (three a b c) + support3 (three (-c) (-b) (-a)) + 2*u + 2*v ≤ 0 := by
  norm_num [support3, three, initialSum, Fin.sum_univ_succ]
  linarith

theorem supports_equal (t : ℝ) :
    support3 (three (-1) t 1) + support3 (three (-1) (-t) 1) + 2*1 + 2*1 = 0 := by
  norm_num [support3, three, initialSum, Fin.sum_univ_succ]
  ring

def oneAnchor (t : ℝ) :=
  objective (fun _ => (1 : ℝ)) (three (-1) 0 1) (three (-1) t 1)

theorem formula {t : ℝ} (ht : -1 ≤ t) (hu : t ≤ 1) :
    oneAnchor t = oneAnchor 0 + 2 * max (-t) 0 - 3*t := by
  have h₀ : max (-1 - t) 0 = 0 := max_eq_right (by linarith)
  have h₁ : max (1 - t) 0 = 1 - t := max_eq_left (by linarith)
  norm_num [oneAnchor, objective, penalty, cost, Fin.sum_univ_succ, three,
    show (⊤ : Fin 3) = 2 from rfl, h₀, h₁]
  ring

theorem sharp {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    oneAnchor (-t) - oneAnchor 0 = 5*t ∧
    oneAnchor t - oneAnchor 0 = -3*t ∧
    oneAnchor (-t) + oneAnchor t - 2 * oneAnchor 0 = 2 * |t| := by
  have h₁ := formula (t := -t) (by linarith) (by linarith)
  have h₂ := formula (t := t) (by linarith) hu.le
  rw [neg_neg, max_eq_left ht.le] at h₁
  rw [max_eq_right (by linarith : -t ≤ 0)] at h₂
  rw [abs_of_pos ht]
  constructor
  · linarith
  constructor <;> linarith

end TriplePrice.Profile.Sharp
