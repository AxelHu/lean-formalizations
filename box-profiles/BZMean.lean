import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-! # Uniform finite averages -/

noncomputable section
open Finset
open scoped Classical

namespace BoxRank

variable {ι : Type} [Fintype ι]

def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_add (f g : ι → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : ι → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_scale (k : ℝ) (f : ι → ℝ) :
    avg (fun i => k * f i) = k * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (s : Finset ℕ) (f : ℕ → ι → ℝ) :
    avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, avg (f j) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_nn {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

variable [Nonempty ι]

@[simp] theorem avg_const (k : ℝ) : avg (fun _ : ι => k) = k := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem avg_single {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) (i : ι) :
    f i ≤ (Fintype.card ι : ℝ) * avg f := by
  have ht : 0 < (Fintype.card ι : ℝ) := by positivity
  unfold avg
  rw [mul_div_cancel₀ _ ht.ne']
  exact single_le_sum (f := f) (fun j _ => h j) (mem_univ i)

end BoxRank
