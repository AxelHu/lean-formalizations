module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Isolating a whole sorted list by finitely many thresholds

The prefix weights h are positive integers (only h ≥ 1 is used).
Add one extra threshold at the last coordinate to twice the list h.
The slope gap gives the full one-norm of the error, even at repeated
thresholds. No strict ordering assumption on the trial lists is used.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Pin

open Finset
open scoped Classical
variable {J R : Type*} [Fintype J] [LinearOrder J] [OrderTop J]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def penalty (b t : J → R) (x : R) : R :=
  ∑ i, b i * max (t i-x) 0

def initialSum (s : J → R) (i : J) : R :=
  ∑ j, if j ≤ i then s j else 0

def tail (h : J → R) (j : J) : R :=
  ∑ i, if j ≤ i then h i else 0

def cost (h : J → R) (i : J) : R :=
  2 * h i + if i = ⊤ then 1 else 0

omit [OrderTop J] [LinearOrder R] [IsStrictOrderedRing R] in
theorem flip_sum (h s : J → R) :
    ∑ i, h i * initialSum s i = ∑ j, tail h j * s j := by
  simp only [initialSum, tail, mul_sum, sum_mul]
  rw [sum_comm]
  simp

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem tail_cost (h : J → R) (j : J) :
    tail (cost h) j = 2 * tail h j + 1 := by
  unfold tail
  rw [mul_sum]
  have htop : (∑ i : J, if i = ⊤ then (1:R) else 0) = 1 := by simp
  conv_rhs => rhs; rw [← htop]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases hi : j ≤ i
  · simp [cost, hi]
  · have hne : i ≠ ⊤ := fun e => hi (e.symm ▸ le_top)
    simp [hi, hne]

omit [OrderTop J] in
theorem hinge_sum {b t : J → R} (hb : ∀ i, 2 ≤ b i)
    (ht : Monotone t) (k : J) (x : R) :
    penalty b t (t k) + tail b k * (t k-x) + 2*max (x-t k) 0 ≤ penalty b t x := by
  have hextra : (∑ i, if i = k then 2*max (x-t k) 0 else 0) = 2*max (x-t k) 0 := by simp
  unfold penalty tail
  rw [sum_mul]
  conv_lhs => rhs; rw [← hextra]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hi : 2 ≤ b i := hb i
  have hi0 : 0 ≤ b i := by linarith
  by_cases he : i = k
  · subst i
    simp only [le_refl, ite_true, sub_self, max_self, mul_zero, zero_add]
    by_cases h : t k ≤ x
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      nlinarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)]
    · have hl := le_of_not_ge h
      rw [max_eq_right (sub_nonpos.mpr hl), max_eq_left (sub_nonneg.mpr hl)]
      ring_nf
      exact le_rfl
  simp only [he, ite_false, add_zero]
  by_cases h : k ≤ i
  · rw [ite_eq_left h, max_eq_left (sub_nonneg.mpr (ht h))]
    have hu := mul_le_mul_of_nonneg_left (le_max_left (t i-x) (0:R)) hi0
    linarith
  · rw [ite_eq_right h, max_eq_right (sub_nonpos.mpr (ht (le_of_not_ge h)))]
    simpa using mul_nonneg hi0 (le_max_right (t i-x) 0)

theorem hinge (h : J → R) (hh : ∀ j, 1 ≤ h j)
    {t : J → R} (ht : Monotone t) (k : J) (x : R) :
    penalty (cost h) t (t k) + 2*tail h k*(t k-x) + |t k-x| ≤
    penalty (cost h) t x := by
  have hb : ∀ i, 2 ≤ cost h i := by
    intro i
    unfold cost
    split <;> linarith [hh i]
  have hl := hinge_sum hb ht k x
  rw [tail_cost] at hl
  rcases le_total (t k) x with htx|hxt
  · rw [abs_of_nonpos (sub_nonpos.mpr htx)]
    rw [max_eq_left (sub_nonneg.mpr htx)] at hl
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hxt)]
    rw [max_eq_right (sub_nonpos.mpr hxt)] at hl
    linarith

def objective (h t s : J → R) : R := ∑ k, penalty (cost h) t (s k)

theorem one_list (h t s : J → R) (hh : ∀ j, 1 ≤ h j) (ht : Monotone t) :
    objective h t t +
      2*((∑ i, h i * initialSum t i) - (∑ i, h i * initialSum s i)) +
      (∑ k, |t k - s k|) ≤ objective h t s := by
  rw [flip_sum, flip_sum, ← sum_sub_distrib, mul_sum]
  unfold objective
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← mul_sub, ← mul_assoc]
  exact hinge h hh ht k (s k)

/-- All bonds share one supporting inequality. Their sizes may differ. -/
theorem pinning {I : Type*} [Fintype I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, LinearOrder (A i)] [∀ i, OrderTop (A i)]
    (h t s : (i : I) → A i → R)
    (hh : ∀ i j, 1 ≤ h i j) (ht : ∀ i, Monotone (t i))
    (hs : ∑ i, ∑ j, h i j * initialSum (s i) j ≤ ∑ i, ∑ j, h i j * initialSum (t i) j) :
    (∑ i, objective (h i) (t i) (t i)) + (∑ i, ∑ k, |t i k - s i k|) ≤
    ∑ i, objective (h i) (t i) (s i) := by
  have he := sum_le_sum (s := univ) (fun i _ => one_list (h i) (t i) (s i) (hh i) (ht i))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib] at he
  linarith only [he, hs]

end TriplePrice.Pin
