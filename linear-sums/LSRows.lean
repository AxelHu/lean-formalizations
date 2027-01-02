import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A witness uses variables of one row as selected inputs of another. -/
open Finset
noncomputable section
namespace LinearSums

structure Row (κ : Type*) where
  n : ℕ
  a : Fin n → ℝ
  nz : ∀ i, a i ≠ 0
  color : Fin n → κ

variable {κ : Type*}

abbrev Input (v : Row κ) := Fin v.n → ℝ
abbrev Assignment (v w : Row κ) := Fin w.n → Option (Fin v.n)

def value (v : Row κ) (x : Input v) : ℝ := ∑ i, v.a i * x i

def emptyRow (κ : Type*) : Row κ :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i, Fin.elim0⟩

variable {u v w : Row κ}

def pull (m : Assignment v w) (x : Input v) : Input w :=
  fun j => (m j).elim 0 x

def matchesColor (m : Assignment v w) : Prop :=
  ∀ j i, m j = some i → w.color j = v.color i

def groupSum (m : Assignment v w) (i : Fin v.n) : ℝ :=
  ∑ j with m j = some i, w.a j

theorem by_groups (m : Assignment v w) (x : Input v) :
    value w (pull m x) = ∑ i, groupSum m i * x i := by
  unfold value
  rw [← sum_fiberwise univ m (fun j => w.a j * pull m x j), Fintype.sum_option]
  have hz : (∑ j with m j = none, w.a j * pull m x j) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [pull, (mem_filter.mp hj).2]
  rw [hz,zero_add]
  apply sum_congr rfl
  intro i _
  rw [groupSum, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  simp [pull,(mem_filter.mp hj).2]

theorem recover_iff (m : Assignment v w) (c : ℝ) :
    (∀ x, value w (pull m x) = c * value v x) ↔
      ∀ i, groupSum m i = c * v.a i := by
  constructor
  · intro h i
    have h' := h (fun j => if j = i then 1 else 0)
    rw [by_groups] at h'
    simpa [value] using h'
  · intro h x
    rw [by_groups, value, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [h i,mul_assoc]

structure Witness (v w : Row κ) where
  slots : Assignment v w
  colors : matchesColor slots
  scalar : ℝ
  nz : scalar ≠ 0
  recover : ∀ x, value w (pull slots x) = scalar * value v x

def refl (v : Row κ) : Witness v v :=
  ⟨some,by intro j i h; cases h; rfl, 1, one_ne_zero, by
    intro x
    rw [one_mul]
    rfl⟩

def unused (w : Row κ) : Witness (emptyRow κ) w :=
  ⟨fun _ => none,by intro j i; exact Fin.elim0 i, 1, one_ne_zero, by
    apply (recover_iff _ _).mpr
    intro i
    exact Fin.elim0 i⟩

theorem Witness.hits (e : Witness v w) (i : Fin v.n) : ∃ j, e.slots j = some i := by
  by_contra h
  have he : groupSum e.slots i = 0 := by
    apply sum_eq_zero
    intro j hj
    exact (h ⟨j,(mem_filter.mp hj).2⟩).elim
  rw [(recover_iff _ _).mp e.recover] at he
  exact mul_ne_zero e.nz (v.nz i) he

def compose (f : Witness u v) (g : Witness v w) : Witness u w where
  slots j := (g.slots j).bind f.slots
  colors := by
    intro j i h
    cases he : g.slots j with
    | none => simp [he] at h
    | some l =>
      exact (g.colors j l he).trans (f.colors l i (by simpa [he] using h))
  scalar := g.scalar * f.scalar
  nz := mul_ne_zero g.nz f.nz
  recover x := by
    have hp : pull (fun j => (g.slots j).bind f.slots : Assignment u w) x =
        pull g.slots (pull f.slots x) := by
      funext j
      simp only [pull]
      cases g.slots j <;> rfl
    rw [hp,g.recover,f.recover,mul_assoc]

end LinearSums
