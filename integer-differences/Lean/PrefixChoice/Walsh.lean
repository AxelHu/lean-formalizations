module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Integral Walsh orthogonality on binary words
-/

@[expose] public section
namespace PrefixChoice.Stencil
open Finset

abbrev Word (d : ℕ) := Fin d → ZMod 2
abbrev Coord (d : ℕ) := {x : Word d // x ≠ 0}

def bitSign (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

theorem bit_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  have h := u.val_lt
  have : u.val = 0 ∨ u.val = 1 := by omega
  rcases this with a | a
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val u,a,Nat.cast_zero])
  exact Or.inr (by rw [← ZMod.natCast_zmod_val u,a,Nat.cast_one])

theorem bit_add (u v : ZMod 2) : bitSign (u+v) = bitSign u * bitSign v := by
  rcases bit_cases u with rfl | rfl <;>
    rcases bit_cases v with rfl | rfl <;> decide

theorem bit_sub (u : ZMod 2) : bitSign (-u) = bitSign u := by
  rcases bit_cases u with rfl | rfl <;> decide

variable {d : ℕ}

def chi (a x : Word d) : ℤ := ∏ i, bitSign (a i * x i)

@[simp] theorem chi_zero (a : Word d) : chi a 0 = 1 := by simp [chi,bitSign]

theorem chi_comm (a x : Word d) : chi a x = chi x a := by
  simp only [chi,mul_comm]

@[simp] theorem zero_chi (x : Word d) : chi 0 x = 1 := by rw [chi_comm,chi_zero]

theorem chi_add (a x y : Word d) : chi a (x+y) = chi a x * chi a y := by
  simp only [chi,Pi.add_apply,mul_add,bit_add,prod_mul_distrib]

theorem chi_sub (a x y : Word d) : chi a (x-y) = chi a x * chi a y := by
  rw [sub_eq_add_neg,chi_add]
  simp only [chi,Pi.neg_apply,mul_neg,bit_sub]

theorem chi_sum {I : Type*} (a : Word d) (f : I → Word d) (s : Finset I) :
    chi a (∑ i ∈ s, f i) = ∏ i ∈ s, chi a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,prod_insert hj,chi_add,ih]

theorem word_count (d : ℕ) : Fintype.card (Word d) = 2^d := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

theorem coord_count (d : ℕ) : Fintype.card (Coord d) = 2^d - 1 := by
  have h : Fintype.card {x : Word d // x = 0} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨0,rfl⟩,fun x => Subtype.ext x.property⟩
  exact (Fintype.card_subtype_compl (fun x : Word d => x = 0)).trans
    (by rw [h,word_count])

def unit (i : Fin d) : Word d := fun j => if j = i then 1 else 0

theorem chi_unit (a : Word d) (i : Fin d) : chi a (unit i) = bitSign (a i) := by
  rw [chi,prod_eq_single_of_mem i (mem_univ i)]
  · simp [unit]
  intro j _ hj
  simp [unit,hj,bitSign]

theorem orthogonal (a : Word d) :
    ∑ x, chi a x = if a = 0 then (2 : ℤ)^d else 0 := by
  by_cases he : a = 0
  · simp [he]
  rw [ite_eq_right he]
  have h : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact he (funext hn)
  obtain ⟨i,hi⟩ := h
  have ht : ∑ x, chi a x = ∑ x, -chi a x := by
    apply Fintype.sum_equiv (Equiv.addRight (unit i))
    intro x
    change chi a x = - chi a (x + unit i)
    simp [chi_add,chi_unit,bitSign,hi]
  rw [sum_neg_distrib] at ht
  omega

end PrefixChoice.Stencil
