import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! A one-step bound for arbitrary coupled transverse bins. The constant is one. -/

noncomputable section

namespace FlatIncidence

open Filter
open scoped Topology

namespace Bin

variable {P : Type*} [DecidableEq P]

def hit (a : P → ℤ) (p : P) (i : ℤ) : ℝ := if i = a p then 1 else 0

def above (a : P → ℤ) (p : P) (i : ℤ) : ℝ := if a p < i then 1 else 0

def miss (p : P) (i : ℤ) (q : P) (j : ℤ) : ℝ :=
  if p = q ∧ i < j then 0 else 1

/-- On a failed step, a decrease and a hit at the start are disjoint. -/
theorem charge (a : P → ℤ) (p : P) (i : ℤ) (q : P) (j : ℤ) :
    hit a p i + above a p i ≤ above a q j + miss p i q j := by
  unfold hit above miss
  by_cases h : p = q
  · subst q
    split_ifs <;> first | omega | norm_num
  · simp only [h, false_and, if_false]
    split_ifs <;> first | omega | norm_num

variable {Ω : Type*} [Fintype Ω]

/-- The sum of the masses at one arbitrary selected height in each bin
is bounded by the probability of a transverse change or failure to rise. -/
theorem selected_mass (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p q : Ω → P) (i j : Ω → ℤ)
    (same : ∀ f : P → ℤ → ℝ,
      ∑ x, w x * f (p x) (i x) = ∑ x, w x * f (q x) (j x))
    (a : P → ℤ) :
    ∑ x, w x * hit a (p x) (i x) ≤
      ∑ x, w x * miss (p x) (i x) (q x) (j x) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (charge a (p x) (i x) (q x) (j x)) (hw x)
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [same (above a), add_comm] at h
  exact le_of_add_le_add_left h

end Bin

end FlatIncidence
