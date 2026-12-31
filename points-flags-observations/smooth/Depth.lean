import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Real.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FlagRecovery.Smooth
open Filter
open scoped Topology

/-! A path of increase at least one per step.  We allow arbitrarily
large jumps.  The observation frequency is the inverse of this path. -/

structure Depth where
  w : ℕ → ℝ
  initial : w 0 = 0
  step : ∀ n, w n + 1 ≤ w (n + 1)

namespace Depth
variable (W : Depth)

theorem lower (n : ℕ) : (n : ℝ) ≤ W.w n := by
  induction n with
  | zero => simp [W.initial]
  | succ n h =>
    rw [Nat.cast_succ]
    linarith [W.step n]

theorem mono : Monotone W.w :=
  monotone_nat_of_le_succ (fun n => by linarith [W.step n])

theorem reaches (m : ℕ) : ∃ n, (m : ℝ) ≤ W.w n := ⟨m, W.lower m⟩

def cut (m : ℕ) : ℕ := Nat.find (W.reaches m)

theorem hit (m : ℕ) : (m : ℝ) ≤ W.w (W.cut m) := Nat.find_spec (W.reaches m)

theorem miss {m n : ℕ} (hn : n < W.cut m) : W.w n < (m : ℝ) :=
  lt_of_not_ge (Nat.find_min (W.reaches m) hn)

theorem short (m : ℕ) : W.cut m ≤ m := Nat.find_min' (W.reaches m) (W.lower m)

theorem late : Tendsto W.cut atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (W.w n))] with m hm
  exact le_of_not_gt (fun h => hm.not_ge ((W.hit m).trans (W.mono h.le)))

def stamp (n : ℕ) := ⌊W.w n⌋₊

theorem length (n : ℕ) : n ≤ W.stamp n := Nat.le_floor (W.lower n)

theorem grows : Tendsto W.stamp atTop atTop :=
  tendsto_atTop_mono W.length tendsto_id

theorem sample (n : ℕ) : W.cut (W.stamp n) = n := by
  apply le_antisymm
  · exact Nat.find_min' (W.reaches _) (Nat.floor_le ((Nat.cast_nonneg n).trans (W.lower n)))
  · by_contra! h
    have h₁ := (W.step _).trans (W.mono h)
    have h₂ := W.hit (W.stamp n)
    have h₃ : W.w n < (W.stamp n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith

def fraction (n : ℕ) : ℝ := n / W.w n
def frequency (m : ℕ) : ℝ := (W.cut m : ℝ) / m

theorem fraction_nonneg (n : ℕ) : 0 ≤ W.fraction n :=
  div_nonneg (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans (W.lower n))

theorem fraction_le (n : ℕ) : W.fraction n ≤ 1 := by
  cases n with
  | zero => simp [fraction]
  | succ n =>
    have h := W.lower (n+1)
    exact (div_le_one (lt_of_lt_of_le (by positivity) h)).mpr h

theorem lower_compare (m : ℕ) : W.fraction (W.cut m) ≤ W.frequency m := by
  cases m with
  | zero => simp [frequency, fraction, show W.cut 0 = 0 from Nat.eq_zero_of_le_zero (W.short 0)]
  | succ m => exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (W.hit _)

theorem upper_compare {m : ℕ} (hm : 0 < m) :
    W.frequency m ≤ W.fraction (W.cut m - 1) + 1 / m := by
  have ht : 0 < W.cut m := by
    by_contra! h
    have h₀ := W.hit m
    rw [Nat.eq_zero_of_le_zero h, W.initial] at h₀
    exact (show 0 < (m : ℝ) by positivity).not_ge h₀
  have he : W.frequency m = ((W.cut m - 1 : ℕ) : ℝ) / m + 1 / m := by
    unfold frequency
    rw [← add_div, Nat.cast_sub ht, Nat.cast_one, sub_add_cancel]
  rw [he]
  refine add_le_add ?_ (le_refl _)
  have hs := W.miss (show W.cut m - 1 < W.cut m by omega)
  by_cases h : W.cut m - 1 = 0
  · simp [h, fraction]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (lt_of_lt_of_le (by positivity) (W.lower _)) hs.le

theorem stamp_compare {n : ℕ} (hn : 0 < n) :
    W.frequency (W.stamp n) ≤ W.fraction n + 1 / n := by
  unfold frequency fraction
  rw [W.sample]
  have hn' : 0 < (n : ℝ) := by positivity
  have h := W.lower n
  have h' : (n : ℝ) ≤ W.stamp n := by exact_mod_cast W.length n
  have h₀ := hn'.trans_le h'
  have h₁ := hn'.trans_le h
  have h₂ : W.w n < (W.stamp n : ℝ) + 1 := Nat.lt_floor_add_one _
  calc
    _ ≤ (n : ℝ) / W.w n + 1 / W.stamp n := by
      rw [← sub_le_iff_le_add']
      field_simp
      nlinarith
    _ ≤ _ := add_le_add (le_refl _) (one_div_le_one_div_of_le hn' h')
end Depth
end FlagRecovery.Smooth
