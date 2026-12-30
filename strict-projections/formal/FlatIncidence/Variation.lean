import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite total variation under changes of law and refinement by an observed label. -/

noncomputable section

namespace FlatIncidence

namespace Variation

open Finset

variable {U D L : Type*} [Fintype U] [Fintype D] [Fintype L]

/-- Within one conditioning bin use unnormalized nonnegative masses.
The zero bin admits any probability vector. -/
def mass (a : U → D → ℝ) (u : U) : ℝ := ∑ d, a u d

structure Kernel (a : U → D → ℝ) (q : D → ℝ) : Prop where
  nonneg : ∀ u d, 0 ≤ a u d
  pos : ∀ d, 0 ≤ q d
  norm : ∑ d, q d = 1
  recover : ∀ d, (∑ u, mass a u) * q d = ∑ u, a u d

/-- Twice the total variation, before normalizing the conditioning bin. -/
def defect (a : U → D → ℝ) (q : D → ℝ) : ℝ :=
  ∑ u, ∑ d, |a u d - mass a u * q d|

def diff (a b : U → D → ℝ) : ℝ := ∑ u, ∑ d, |a u d - b u d|

theorem marginal (a b : U → D → ℝ) :
    ∑ u, |mass a u - mass b u| ≤ diff a b := by
  refine sum_le_sum fun u _ => ?_
  unfold mass
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem kernel_change {a b : U → D → ℝ} {q r : D → ℝ}
    (ha : Kernel a q) (hb : Kernel b r) :
    (∑ u, mass b u) * ∑ d, |q d - r d| ≤ 2 * diff a b := by
  let A := ∑ u, mass a u
  let B := ∑ u, mass b u
  have bpos : 0 ≤ B := sum_nonneg fun u _ => sum_nonneg fun d _ => hb.nonneg u d
  have one (d : D) : B * |q d - r d| ≤
      |B-A| * q d + ∑ u, |a u d - b u d| := by
    rw [show B * |q d - r d| = |B * (q d - r d)| by rw [abs_mul, abs_of_nonneg bpos],
      show B * (q d - r d) = (B-A) * q d + (A * q d - B * r d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (ha.pos d), show A * q d = _ from ha.recover d,
      show B * r d = _ from hb.recover d, ← sum_sub_distrib (f := fun u => a u d)]
    exact add_le_add_right (abs_sum_le_sum_abs (fun u => a u d - b u d) univ) _
  have total : |B - A| ≤ diff a b := by
    rw [abs_sub_comm]
    unfold A B
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (marginal a b)
  have h := sum_le_sum (s := univ) fun d _ => one d
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ha.norm, mul_one,
    sum_comm (f := fun d u => |a u d - b u d|)] at h
  change B * _ ≤ _
  change B * _ ≤ |B - A| + diff a b at h
  linarith

theorem stability {a b : U → D → ℝ} {q r : D → ℝ}
    (ha : Kernel a q) (hb : Kernel b r) :
    defect a q ≤ defect b r + 4 * diff a b := by
  have one (u : U) (d : D) :
      |a u d - mass a u * q d| ≤ |b u d - mass b u * r d| +
        |a u d - b u d| + |mass b u - mass a u| * q d +
        mass b u * |q d - r d| := by
    have hp : 0 ≤ mass b u := sum_nonneg fun d _ => hb.nonneg u d
    rw [show a u d - mass a u * q d = ((b u d - mass b u * r d) +
        (a u d - b u d)) + (mass b u - mass a u) * q d +
          mass b u * (r d - q d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul (mass b u), abs_of_nonneg hp, abs_sub_comm (r d) (q d)]
    apply add_le_add_left
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (ha.pos d)]
    exact add_le_add_left (abs_add_le _ _) _
  have h := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun d _ => one u d
  simp only [sum_add_distrib, ← mul_sum, ha.norm, mul_one, ← sum_mul] at h
  have hm := marginal b a
  have rev : diff b a = diff a b := by
    unfold diff
    simp only [abs_sub_comm (b _ _) (a _ _)]
  rw [rev] at hm
  have hk := kernel_change ha hb
  unfold defect diff at *
  linarith

def branch [DecidableEq L] (a : U → D → ℝ) (g : U → L) (l : L) (u : U) (d : D) :=
  if g u = l then a u d else 0

/-- Adjoin any function of the observed variable. The direct bound is two. -/
theorem refine_two [DecidableEq L] (a : U → D → ℝ) (g : U → L)
    (q : D → ℝ) (r : L → D → ℝ) (hr : ∀ l, Kernel (branch a g l) (r l)) :
    ∑ l, defect (branch a g l) (r l) ≤ 2 * defect a q := by
  have step (b : U → D → ℝ) (s : D → ℝ) (hs : Kernel b s) :
      defect b s ≤ 2 * defect b q := by
    have lower (d : D) :
        ∑ u, |b u d - mass b u * s d| ≤ 2 * ∑ u, |b u d - mass b u * q d| := by
      have h := sum_le_sum (s := univ) fun u _ =>
        abs_sub_le (b u d) (mass b u * q d) (mass b u * s d)
      rw [sum_add_distrib] at h
      have diffmass : ∑ u, |mass b u * q d - mass b u * s d| =
          |∑ u, (b u d - mass b u * q d)| := by
        rw [sum_sub_distrib, ← sum_mul, ← hs.recover d, ← mul_sub, abs_mul,
          abs_of_nonneg (show 0 ≤ ∑ u, mass b u from sum_nonneg fun u _ =>
            sum_nonneg fun x _ => hs.nonneg u x), sum_mul]
        apply sum_congr rfl
        intro u _
        rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ mass b u from
          sum_nonneg fun x _ => hs.nonneg u x), abs_sub_comm]
      rw [diffmass] at h
      linarith [abs_sum_le_sum_abs (fun u => b u d - mass b u * q d) univ]
    unfold defect
    rw [sum_comm, sum_comm (f := fun u d => |b u d - mass b u * q d|), mul_sum]
    exact sum_le_sum fun d _ => lower d
  apply le_trans (sum_le_sum fun l _ => step _ _ (hr l))
  rw [← mul_sum]
  refine le_of_eq (congrArg (fun t : ℝ => 2 * t) ?_)
  unfold defect
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_eq_single (g u)]
  · simp [mass, branch]
  · intro l _ ne
    simp [mass, branch, Ne.symm ne]
  · simp

end Variation

end FlatIncidence
