import FlatIncidence.MaxBin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

/-! The conditional Shannon bound, starting from the coupling itself. -/

noncomputable section

namespace FlatIncidence

open Filter
open scoped Topology

namespace Bin

open Finset
variable {Ω P : Type*} [Fintype Ω] [Fintype P] [DecidableEq P]

/-- All logarithms in this module are natural. -/
def entropy (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x, w x * (-Real.log (f x))

theorem tangent (w f : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hf : ∀ x, 0 < f x) {r : ℝ} (hr : 0 < r) (hs : ∑ x, w x * f x ≤ r) :
    -Real.log r ≤ entropy w f := by
  have aux (x : Ω) : w x * (1 - Real.log r) - w x * f x / r ≤
      w x * (-Real.log (f x)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf x) hr)
    rw [Real.log_div (hf x).ne' hr.ne'] at h
    rw [mul_div_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (hw x)
  apply le_trans _ (sum_le_sum fun x _ => aux x)
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hn]
  have := (div_le_one hr).mpr hs
  rw [div_eq_mul_inv] at this
  linarith

variable (w : Ω → ℝ) (p : Ω → P) (i : Ω → ℤ)

def mass (b : P) : ℝ := ∑ x : {x // p x = b}, w x

def cell (b : P) (a : ℤ) : ℝ :=
  ∑ x : {x // p x = b}, w x * hit (fun _ : P => a) b (i x)

def chance (x : Ω) : ℝ := cell w p i (p x) (i x) / mass w p (p x)

omit [Fintype P] in
theorem chance_pos (hw : ∀ x, 0 < w x) (x : Ω) : 0 < chance w p i x := by
  let z : {y // p y = p x} := ⟨x,rfl⟩
  have a : 0 < mass w p (p x) :=
    sum_pos (fun y _ => hw y) ⟨z, mem_univ _⟩
  have b : 0 < cell w p i (p x) (i x) := by
    unfold cell
    refine sum_pos' ?_ ⟨z, mem_univ _, ?_⟩
    · intro y _
      apply mul_nonneg (hw y).le
      unfold hit
      split <;> norm_num
    · simpa [z, hit] using hw x
  exact div_pos b a

theorem chance_cost [Nonempty Ω] (hw : ∀ x, 0 < w x) :
    ∃ a : P → ℤ,
      ∑ x, w x * chance w p i x ≤ ∑ x, w x * hit a (p x) (i x) := by
  have mode (b : P) : ∃ t : ℤ, ∀ x, cell w p i b (i x) ≤ cell w p i b t := by
    obtain ⟨x, -, hx⟩ := exists_max_image univ (fun y => cell w p i b (i y))
      univ_nonempty
    exact ⟨i x, fun y => hx y (mem_univ _)⟩
  choose a ha using mode
  refine ⟨a, ?_⟩
  rw [← Fintype.sum_fiberwise p (fun x => w x * chance w p i x),
    ← Fintype.sum_fiberwise p (fun x => w x * hit a (p x) (i x))]
  refine sum_le_sum fun b _ => ?_
  by_cases h : Nonempty {y // p y = b}
  · have hb : 0 < mass w p b := sum_pos (fun y _ => hw y) univ_nonempty
    calc
      _ ≤ ∑ x : {y // p y = b}, w x * (cell w p i b (a b) / mass w p b) := by
        apply sum_le_sum
        intro x _
        unfold chance
        rw [x.property]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ha b _) hb.le)
          (hw _).le
      _ = mass w p b * (cell w p i b (a b) / mass w p b) := (sum_mul _ _ _).symm
      _ = cell w p i b (a b) := mul_div_cancel₀ _ hb.ne'
      _ = _ := by
        unfold cell
        apply sum_congr rfl
        intro x _
        rw [x.property]
        rfl
  · have : IsEmpty {y // p y = b} := not_nonempty_iff.mp h
    simp

/-- Entropy of the longitudinal label given the transverse label for
any finite law, obtained directly from a self-coupling. Restrict the
sample space to its positive atoms before applying the theorem. -/
theorem conditional [Nonempty Ω] (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1)
    (q : Ω → P) (j : Ω → ℤ)
    (same : ∀ f : P → ℤ → ℝ,
      ∑ x, w x * f (p x) (i x) = ∑ x, w x * f (q x) (j x))
    {r : ℝ} (hr : 0 < r) (bad : ∑ x, w x * miss (p x) (i x) (q x) (j x) ≤ r) :
    -Real.log r ≤ entropy w (chance w p i) := by
  obtain ⟨a, ha⟩ := chance_cost w p i hw
  apply tangent w _ (fun x => (hw x).le) hn (chance_pos w p i hw) hr
  exact ha.trans ((selected_mass w (fun x => (hw x).le) p q i j same a).trans bad)

end Bin

end FlatIncidence
