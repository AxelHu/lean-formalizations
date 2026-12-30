import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LettersAndProducts

/-! ### PhaseEntropy -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Exact finite-word entropy in bits. -/

open Finset
abbrev Words (n : ℕ) := Fin n → Bool

def weight (p : ℝ) (b : Bool) := if b then p else 1 - p

def mass (p : ℝ) {n : ℕ} (x : Words n) := ∏ i, weight p (x i)

def phi (x : ℝ) := -(x * Real.log x) / Real.log 2

def binary (p : ℝ) := phi p + phi (1-p)

variable {p : ℝ} {n : ℕ}

theorem weight_pos (hp : 0 < p) (hu : p < 1) (b : Bool) : 0 < weight p b := by
  cases b
  · exact sub_pos.mpr hu
  exact hp

theorem mass_pos (hp : 0 < p) (hu : p < 1) (w : Words n) : 0 < mass p w :=
  prod_pos fun _ _ => weight_pos hp hu _

theorem split_sum (f : ℝ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ x : Words (n+1), f (mass p x) =
      ∑ b : Bool, ∑ w : Words n, f (weight p b * mass p w) := by
  let e := Fin.consEquiv (n := n) (fun _ => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun b _ => sum_congr rfl (fun w _ => ?_))
  change f (mass p (Fin.cons (α := fun _ : Fin (n+1) => Bool) b w)) = _
  rw [mass, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mass]

theorem normalized (p : ℝ) (n : ℕ) : ∑ w : Words n, mass p w = 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    refine (split_sum id p n).trans ?_
    simp only [id, ← mul_sum, ih, mul_one, Fintype.sum_bool, weight]
    simp

theorem phi_prod {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phi (x*y) = phi x * y + x * phi y := by
  unfold phi
  rw [Real.log_mul hx.ne' hy.ne']
  ring

theorem joint (hp : 0 < p) (hu : p < 1) (n : ℕ) :
    ∑ w : Words n, phi (mass p w) = n * binary p := by
  induction n with
  | zero => simp [phi, mass]
  | succ n ih =>
    rw [split_sum]
    simp_rw [fun b (w : Words n) => phi_prod (weight_pos hp hu b) (mass_pos hp hu w)]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, normalized, ih, mul_one]
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp [weight, binary]
    ring

end PlaneWord
end

/-! ### PhaseRates -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Entropy of the **observed projective product**, with the probability
of each class defined by adding the masses of all words in its fibre. -/

open Finset Filter
open scoped Topology

variable {n : ℕ} {p : ℝ}

def observed (w : Words n) := projective (List.ofFn w)

theorem observed_inj (n : ℕ) : Function.Injective (observed (n := n)) :=
  class_injective.comp List.ofFn_injective

def law (p : ℝ) (n : ℕ) (m : Mat ℝ) :=
  ∑ w : Words n, if m = observed w then mass p w else 0

def states (n : ℕ) : Finset (Mat ℝ) := univ.image (observed (n := n))

theorem fibre (p : ℝ) (w : Words n) : law p n (observed w) = mass p w := by
  unfold law
  simp_rw [(observed_inj n).eq_iff]
  exact sum_ite_eq_of_mem univ w (mass p) (mem_univ _)

theorem change_variables (f : ℝ → ℝ) (p : ℝ) (n : ℕ) :
    ∑ m ∈ states n, f (law p n m) = ∑ w : Words n, f (mass p w) := by
  rw [states, sum_image (observed_inj n).injOn]
  simp_rw [fibre]

theorem total_mass (p : ℝ) (n : ℕ) : ∑ m ∈ states n, law p n m = 1 :=
  (change_variables id p n).trans (normalized p n)

def entropy (p : ℝ) (n : ℕ) := ∑ m ∈ states n, phi (law p n m)

theorem projective_entropy (hp : 0 < p) (hu : p < 1) (n : ℕ) :
    entropy p n = n * binary p :=
  (change_variables phi p n).trans (joint hp hu n)

theorem rate (hp : 0 < p) (hu : p < 1) :
    Tendsto (fun n : ℕ => entropy p n / n) atTop (𝓝 (binary p)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n:ℝ) ≠ 0 := by positivity
  exact (projective_entropy hp hu n ▸ (mul_div_cancel_left₀ (binary p) h).symm :
    binary p = entropy p n / n)

end PlaneWord
end
