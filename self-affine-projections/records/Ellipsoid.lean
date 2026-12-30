import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat

noncomputable section
namespace FlagRecovery.Records
open Finset

namespace Ball

/-- First axis has index zero. Its cost is minus its logarithmic length. -/
def clock (a : ℕ → ℝ) (T : ℝ) (j : ℕ) : ℝ :=
  ∑ b ∈ range j, (a b - T)

/-- Logarithm of the truncated ellipsoid kernel. -/
def least (a : ℕ → ℝ) (T : ℝ) (e : ℕ) : ℝ :=
  (range (e + 1)).inf' nonempty_range_add_one (clock a T)

/-- Logarithm of a prefix contribution divided by the nominal volume.
Here s is the logarithmic probability divided by the product of the
first q axis lengths, also in logarithmic coordinates. -/
def cost (a : ℕ → ℝ) (T : ℝ) (e q : ℕ) (s : ℝ) : ℝ :=
  s + least a T e - clock a T q

variable {a : ℕ → ℝ} {T S : ℝ} {e q j : ℕ}

theorem clock_step : clock a T (j + 1) = clock a T j + (a j - T) :=
  sum_range_succ _ _

theorem compare (hj : j ≤ e) : least a T e ≤ clock a T j :=
  inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hj))

theorem before (hl : ∀ i < q, a i ≤ T) (hj : j ≤ q) :
    clock a T q ≤ clock a T j := by
  have h : ∀ k, j ≤ k → k ≤ q → clock a T k ≤ clock a T j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih =>
      intro hq
      rw [clock_step]
      exact (add_le_of_nonpos_right (sub_nonpos.mpr (hl k hq))).trans
        (ih (Nat.le_of_succ_le hq))
  exact h q hj le_rfl

theorem after (hr : ∀ i, q ≤ i → i < e → T ≤ a i) (hj : q ≤ j) (he : j ≤ e) :
    clock a T q ≤ clock a T j := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    rw [clock_step]
    exact (ih (Nat.le_of_succ_le he)).trans
      (le_add_of_nonneg_right (sub_nonneg.mpr (hr j h he)))

theorem on_window (hq : q ≤ e) (hl : ∀ i < q, a i ≤ T)
    (hr : ∀ i, q ≤ i → i < e → T ≤ a i) : cost a T e q S = S := by
  have h : clock a T q ≤ least a T e := by
    apply le_inf'
    intro j hj
    rcases le_total j q with h | h
    · exact before hl h
    · exact after hr h (Nat.le_of_lt_succ (mem_range.mp hj))
  unfold cost
  rw [le_antisymm (compare hq) h]
  ring

theorem left (hq : q < e) : cost a T e q S ≤ S - (T - a q) := by
  have h := compare (a := a) (T := T) (j := q+1) hq
  rw [clock_step] at h
  unfold cost
  linarith

theorem right (hq : q + 1 ≤ e) : cost a T e (q + 1) S ≤ S - (a q - T) := by
  unfold cost
  rw [clock_step]
  linarith [compare (a := a) (T := T) (Nat.le_of_succ_le hq)]

theorem no_gain (hq : q ≤ e) : cost a T e q S ≤ S := by
  unfold cost
  linarith [compare (a := a) (T := T) hq]

/-- Noninteger dimension q+δ, normalized with the centered score sδ. -/
def tilted (a : ℕ → ℝ) (T δ : ℝ) (e q : ℕ) (sδ : ℝ) :=
  cost a T e q sδ + δ * (T - a q)

theorem fractional_bound {δ : ℝ} (hq : q < e) :
    tilted a T δ e q S ≤ S - max ((1 - δ) * (T - a q)) (δ * (a q - T)) := by
  rw [le_sub_comm, max_le_iff]
  unfold tilted
  constructor
  · linarith [left (a := a) (S := S) (T := T) hq]
  · linarith [no_gain (a := a) (S := S) (T := T) hq.le]

end Ball
end FlagRecovery.Records
