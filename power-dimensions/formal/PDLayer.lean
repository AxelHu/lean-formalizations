import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Multiplicity layers and subadditive losses -/

noncomputable section
open Finset
open scoped Classical

namespace ProductRates

variable {ι V : Type*} [AddCommMonoid V]

def layer (S : Finset ι) (n : ι → ℕ) (k : ℕ) := S.filter (fun i => k < n i)

/-- Each position appears in precisely its multiplicity many layers. -/
theorem sum_layers (S : Finset ι) (n : ι → ℕ) (f : ι → V) :
    (∑ k ∈ range (S.sup n), ∑ i ∈ layer S n k, f i) = ∑ i ∈ S, n i • f i := by
  simp only [layer, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have e : (range (S.sup n)).filter (fun k => k < n i) = range (n i) := by
    ext k
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun h => lt_of_lt_of_le h (le_sup hi)
  rw [← sum_filter, e, sum_const, card_range]

/-- The loss is monotone under adjoining labels and subadditive under union.
The additive monoid can for instance be the vectors of color counts. -/
structure Cost (D : V → ℝ) : Prop where
  nil : D 0 = 0
  inc : ∀ x y, D x ≤ D (x + y)
  add : ∀ x y, D (x + y) ≤ D x + D y

namespace Cost

variable {D : V → ℝ} (h : Cost D)
include h

theorem nonneg (x : V) : 0 ≤ D x := by
  simpa only [h.nil, zero_add] using h.inc 0 x

theorem sum_mono {T S : Finset ι} (e : T ⊆ S) (f : ι → V) :
    D (∑ i ∈ T, f i) ≤ D (∑ i ∈ S, f i) := by
  conv_rhs => rw [← sum_sdiff e, add_comm]
  exact h.inc _ _

theorem sum_le (S : Finset ι) (f : ι → V) :
    D (∑ i ∈ S, f i) ≤ ∑ i ∈ S, D (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [h.nil]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h.add _ _).trans (add_le_add le_rfl ih)

theorem paid {S : Finset ι} {w : ℝ} (f : ι → V)
    (hw : D (∑ i ∈ S, f i) ≤ w) {T : Finset ι} (ht : T ⊆ S) :
    D (∑ i ∈ T, f i) ≤ min w (∑ i ∈ T, D (f i)) :=
  le_min ((h.sum_mono ht f).trans hw) (h.sum_le T f)

end Cost
end ProductRates
