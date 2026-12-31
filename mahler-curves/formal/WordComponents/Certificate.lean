import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-! Finite pruning with an integer head and a seven-term convolution
state. The Boolean computation is checked by kernel reduction. -/

namespace WordComponents

structure Tail where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def zero : Tail := ⟨0,0,0,0,0,0,0⟩

def push (s : Tail) (j : ℤ) : Tail :=
  ⟨s.b-j,s.c-j,s.d+2*j,s.e-j,s.f+j,s.g+j,-j⟩

def step (k : Tail → ℤ → ℤ → Bool) (s : Tail) (u v j : ℤ) : Bool :=
  if -1 ≤ s.a+j ∧ s.a+j ≤ 1 then k (push s j) (5*(u+v*j)) (4*v) else true

def test : ℕ → Tail → ℤ → ℤ → Bool
  | 0, _, u, v => decide (u+5*v ≤ -6321745058635)
  | n+1, s, u, v => step (test n) s u v (-1) && step (test n) s u v 0 &&
      step (test n) s u v 1

theorem certificate : test 20 (push zero 1) 5 4 = true := by
  decide +kernel

theorem test_descend {n : ℕ} {s : Tail} {u v j : ℤ}
    (h : test (n+1) s u v = true)
    (hd : -1 ≤ j ∧ j ≤ 1) (ha : -1 ≤ s.a+j ∧ s.a+j ≤ 1) :
    test n (push s j) (5*(u+v*j)) (4*v) = true := by
  simp only [test,Bool.and_eq_true] at h
  have he : step (test n) s u v j = true := by
    rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  simpa only [step,if_pos ha] using he

end WordComponents
