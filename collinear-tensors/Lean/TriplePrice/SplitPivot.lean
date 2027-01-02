module
public import TriplePrice.SmithEnergy
public import Mathlib.Data.Matrix.Block

/-!
# An integral pivot over a valuation ring

Peel off just the pivot row. Retain a zero column in the remainder. This
asymmetric recursion avoids choosing global enumerations or a division
operation on the ring. Each step comes with two integral factorizations.
-/

@[expose] public section
noncomputable section

namespace TriplePrice.Descent
open Matrix Finset

variable {R : Type*} [CommRing R]
variable {m n p q : Type}

def headBlock (a : R) (E : Matrix m n R) : Matrix (Unit ⊕ m) (Unit ⊕ n) R :=
  fromBlocks (diagonal fun _ : Unit => a) 0 0 E

theorem head_mul [Fintype n] (a b : R) (E : Matrix m n R) (G : Matrix n p R) :
    headBlock a E * headBlock b G = headBlock (a*b) (E*G) := by
  simp [headBlock, fromBlocks_multiply, diagonal_mul_diagonal]

theorem head_diag [DecidableEq m] (a : R) (z : m → R) :
    headBlock a (diagonal z) = diagonal (Sum.elim (fun _ => a) z) :=
  fromBlocks_diagonal _ _

def Through [Fintype p] [Fintype q] (M : Matrix m n R) (N : Matrix p q R) :=
  ∃ (L : Matrix m p R) (Q : Matrix q n R), M = L * N * Q

theorem Through.trans {i j : Type} [Fintype p] [Fintype q] [Fintype i] [Fintype j]
    {M : Matrix m n R} {N : Matrix p q R} {W : Matrix i j R}
    (h : Through M N) (g : Through N W) : Through M W := by
  obtain ⟨L, Q, hL⟩ := h
  obtain ⟨U, V, hU⟩ := g
  exact ⟨L * U, V * Q, by simp only [hL, hU, Matrix.mul_assoc]⟩

theorem Through.head [Fintype p] [Fintype q] {M : Matrix m n R} {N : Matrix p q R}
    (h : Through M N) (a : R) : Through (headBlock a M) (headBlock a N) := by
  obtain ⟨L, Q, he⟩ := h
  exact ⟨headBlock 1 L, headBlock 1 Q, by rw [head_mul, head_mul, one_mul, mul_one, he]⟩

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def residual (M : Matrix m n R) (i : m) (l : m → R) : Matrix {k // k ≠ i} n R :=
  of fun k j => M k.val j - l k.val * M i j

def pivotRows (M : Matrix m n R) (i : m) (l : m → R) : Matrix (Unit ⊕ {k // k ≠ i}) n R :=
  of fun a j => Sum.elim (fun _ => M i j) (fun k => residual M i l k j) a

theorem pivot_rows (M : Matrix m n R) (i : m) (l : m → R) (hi : l i = 1) :
    Through M (pivotRows M i l) ∧ Through (pivotRows M i l) M := by
  let U := Matrix.of fun k => Sum.elim (fun _ : Unit => l k)
    (fun a : {k // k ≠ i} => if a.val = k then (1 : R) else 0)
  let L := Matrix.of (Sum.elim
    (fun _ : Unit => fun k => if i = k then (1 : R) else 0)
    (fun a : {k // k ≠ i} => fun k =>
      (if a.val = k then (1 : R) else 0) - l a.val * (if i = k then 1 else 0)))
  constructor
  · refine ⟨U, 1, ?_⟩
    rw [Matrix.mul_one]
    ext k j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [U, pivotRows, residual, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      ite_mul, one_mul, zero_mul]
    by_cases hk : k = i
    · subst k
      have hne (a : {k // k ≠ i}) : a.val ≠ i := a.property
      simp [hi, hne]
    · have he (a : {k // k ≠ i}) : a.val = k ↔ a = ⟨k, hk⟩ := by simp [Subtype.ext_iff]
      simp only [he, sum_ite_eq', mem_univ, ite_true]
      exact (add_sub_cancel _ _).symm
  · refine ⟨L, 1, ?_⟩
    rw [Matrix.mul_one]
    ext a j
    cases a <;> simp [L, pivotRows, residual, Matrix.mul_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, mul_ite]

theorem pivot_cols (M : Matrix m n R) (i : m) (j : n)
    (l : m → R) (r : n → R)
    (hl : ∀ k, M k j = l k * M i j) (hr : ∀ t, M i t = M i j * r t) :
    Through (pivotRows M i l) (headBlock (M i j) (residual M i l)) ∧
      Through (headBlock (M i j) (residual M i l)) (pivotRows M i l) := by
  let Q := Matrix.of (Sum.elim (fun _ : Unit => r)
    (fun a : n => fun k => if a = k then (1 : R) else 0))
  let V := Matrix.of fun k => Sum.elim (fun _ : Unit => if k = j then (1 : R) else 0)
    (fun a : n => (if k = a then (1 : R) else 0) - (if k = j then r a else 0))
  constructor
  · refine ⟨1, Q, ?_⟩
    rw [Matrix.one_mul]
    ext a t
    cases a <;> simp [Q, pivotRows, headBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      mul_ite, hr t]
  · refine ⟨1, V, ?_⟩
    have he (k : {k // k ≠ i}) : residual M i l k j = 0 := by
      change M k.val j - l k.val * M i j = 0
      rw [hl, sub_self]
    rw [Matrix.one_mul]
    ext a t
    cases a <;> cases t <;>
      simp [V, pivotRows, headBlock, Matrix.mul_apply, mul_sub, sum_sub_distrib,
        mul_ite, he]
    exact (sub_eq_zero.mpr (hr _)).symm

end TriplePrice.Descent
