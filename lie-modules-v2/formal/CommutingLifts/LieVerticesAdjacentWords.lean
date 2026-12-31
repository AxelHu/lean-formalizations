module
public import CommutingLifts.LieVerticesDynkin

/-!
# Normal words for adjacent transpositions in a monoid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

namespace Adjacent

variable {M : Type} [Monoid M] (s : ℕ → M)

structure Relations (n : ℕ) : Prop where
  invol (i : ℕ) (hi : 1 ≤ i) (hin : i < n) : s i * s i = 1
  apart (i j : ℕ) (hi : 1 ≤ i) (hij : i+1 < j) (hj : j < n) :
    s i * s j = s j * s i
  braid (i : ℕ) (hi : 1 ≤ i) (hin : i+1 < n) :
    s (i+1) * s i * s (i+1) = s i * s (i+1) * s i

inductive Word (m : ℕ) : M → Prop
| nil : Word m 1
| cons {i : ℕ} {x : M} (lo : 1 ≤ i) (hi : i < m) (w : Word m x) : Word m (s i * x)

/-- Move j+k to j, using k successive generators. -/
def run (j : ℕ) : ℕ → M
  | 0 => 1
  | k+1 => s j * run (j+1) k

variable {s} {n m j k i : ℕ}

theorem Word.mul {x y : M} (hx : Word s m x) (hy : Word s m y) : Word s m (x*y) := by
  induction hx with
  | nil => simpa using hy
  | cons lo hi _ ih => rw [mul_assoc]; exact .cons lo hi ih

theorem Word.mono {x : M} (hx : Word s m x) (h : m ≤ n) : Word s n x := by
  induction hx with
  | nil => exact .nil
  | cons lo hi _ ih => exact .cons lo (hi.trans_le h) ih

theorem run_word (s : ℕ → M) (hj : 1 ≤ j) (h : j+k ≤ m) : Word s m (run s j k) := by
  induction k generalizing j with
  | zero => rw [run]; exact .nil
  | succ k ih =>
    rw [run]
    exact .cons hj (by omega) (ih (by omega) (by omega))

namespace Relations

variable (r : Relations s n)
include r

theorem commute (hi : 1 ≤ i) (hij : i+1 < j) (hn : j+k ≤ n) :
    s i * run s j k = run s j k * s i := by
  induction k generalizing j with
  | zero => simp [run]
  | succ k ih =>
    rw [run, ← mul_assoc, r.apart i j hi hij (by omega), mul_assoc,
      ih (by omega) (by omega), ← mul_assoc]

theorem slide (hj : 1 ≤ j) (hij : j ≤ i) (hi : i+1 < j+k) (hn : j+k ≤ n) :
    s (i+1) * run s j k = run s j k * s i := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl|hlt
    · cases k with
      | zero => omega
      | succ k =>
        rw [run, run, ← mul_assoc, ← mul_assoc, r.braid j hj (by omega),
          mul_assoc, r.commute hj (show j+1 < j+1+1 by omega) (show j+1+1+k ≤ n by omega)]
        simp only [mul_assoc]
    · rw [run, ← mul_assoc, ← r.apart j (i+1) hj (by omega) (by omega), mul_assoc,
        ih (by omega) hlt (by omega) (by omega), ← mul_assoc]

theorem normal {x : M} (hx : Word s (m+1) x) (hn : m+1 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ m+1 ∧ ∃ y, Word s m y ∧ x = run s j (m+1-j) * y := by
  induction hx with
  | nil =>
    exact ⟨m+1, by omega, le_rfl, 1, .nil, by simp [run]⟩
  | @cons i x hi him _ ih =>
    obtain ⟨j,hj,hjm,y,hy,rfl⟩ := ih
    rw [← mul_assoc]
    by_cases hs : i+1 < j
    · exact ⟨j,hj,hjm,s i*y,.cons hi (by omega) hy,by
        rw [r.commute hi hs (by omega), mul_assoc]⟩
    by_cases h : i+1 = j
    · subst j
      refine ⟨i,hi,by omega,y,hy,?_⟩
      rw [show m+1-i = m+1-(i+1)+1 by omega, run]
    by_cases h : i = j
    · subst j
      refine ⟨i+1,by omega,by omega,y,hy,?_⟩
      rw [show m+1-i = m+1-(i+1)+1 by omega, run, ← mul_assoc,
        r.invol i hi (by omega), one_mul]
    cases i with
    | zero => omega
    | succ i =>
      exact ⟨j,hj,hjm,s i*y,.cons (by omega) (by omega) hy,by
        rw [r.slide hj (show j ≤ i by omega) (by omega) (by omega), mul_assoc]⟩

end Relations
end Adjacent

end LieVertices

end
end CommutingLifts
