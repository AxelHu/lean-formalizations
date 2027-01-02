module
public import PrefixChoice.Common

/-!
# Contraction of entrywise product columns with common pair tests

The index type A labels pairs. The hidden coordinate in every block
is summed, leaving the coordinate specified by y on the other pair.
-/

@[expose] public section
namespace PrefixChoice.Delay
open Finset
open scoped Classical

variable {J A : Type*} {p : ℕ}

def fill (s : J → Trial A p) (y : J → Bool → A) (z : J → A) (j : J) (b : Bool) :=
  if b = (s j).1 then z j else y j b

def hidden (s : J → Trial A p) (y : J → Bool → A) (j : J) :=
  y j (s j).1

theorem fill_eq_iff (s : J → Trial A p) (y : J → Bool → A) (z : J → A) :
    fill s y z = y ↔ z = hidden s y := by
  constructor
  · intro h
    ext j
    simpa [fill,hidden] using congrFun (congrFun h j) (s j).1
  · rintro rfl
    funext j b
    by_cases he : b = (s j).1 <;> simp [fill,hidden,he]

variable [Fintype J] [DecidableEq J] [Fintype A]
noncomputable def mass (l : J → Bool → A → Prop) (s : J → Trial A p)
    (z : J → A) : ℤ :=
  ∏ j, coeff (l j (s j).1) (s j).2 (z j)

noncomputable def strand (w : J → Bool → A → ℤ) (y : J → Bool → A) :=
  ∏ j, w j false (y j false) * w j true (y j true)

noncomputable def kept (w : J → Bool → A → ℤ) (s : J → Trial A p)
    (y : J → Bool → A) :=
  ∏ j, w j (!(s j).1) (y j (!(s j).1))

noncomputable def tested (l : J → Bool → A → Prop) (w : J → Bool → A → ℤ)
    (s : J → Trial A p) := ∏ j, paid (l j) (w j) (s j)

variable (l : J → Bool → A → Prop) (s : J → Trial A p)

theorem project_strand (w : J → Bool → A → ℤ) (y : J → Bool → A) :
    (∑ z, mass l s z * strand w (fill s y z)) =
      kept w s y * tested l w s := by
  unfold tested paid form
  rw [Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro z _
  unfold mass strand kept
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  unfold fill
  cases h : (s j).1 <;> simp only [Bool.not_false,Bool.not_true,
    ite_true, Bool.false_eq_true,Bool.true_eq_false,ite_false] <;> ring

theorem project_unit {Y : Type*} [DecidableEq Y] (D : ℤ)
    (y : Y → J → Bool → A) (hl : ∀ i j b, l j b (y i j b)) (i k : Y) :
    (∑ z, mass l s z * (if i = k ∧ fill s (y i) z = y k then D else 0)) =
      if i = k then D else 0 := by
  by_cases he : i = k
  · subst k
    have h : mass l s (hidden s (y i)) = 1 := prod_eq_one fun j _ => ite_eq_left (hl _ _ _)
    simp only [true_and,fill_eq_iff,mul_ite,mul_zero,Fintype.sum_ite_eq',h,one_mul,ite_true]
  · simp [he]

end PrefixChoice.Delay
