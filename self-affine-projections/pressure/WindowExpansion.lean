import WindowPaths

noncomputable section
namespace FlagRecovery.Pressure

open Finset

namespace Scan

variable {R : Type*} [CommRing R]

open Classical
variable {N n : ℕ}

def held (w : ℕ → ℕ → R) (l b : ℕ) (q : Paths N n) : R :=
  if ∀ i < n, 0 < depth q b i then leaf w l b q else 0

def segment (w : ℕ → ℕ → R) (l : ℕ) (q : Paths N n) : R :=
  if ∀ i < n, 0 < i → 0 < depth q 0 i then leaf w l 0 q else 0

variable (w : ℕ → ℕ → R) (l b : ℕ)

theorem held_push (d : Fin (N + 1)) (q : Paths N n) (hb : b ≠ 0) :
    held w l b (push d q) = step w (l+n) b d * held w l (b + d.val - 1) q := by
  have guard : (∀ i < n+1, 0 < depth (push d q) b i) ↔
      (∀ i < n, 0 < depth q (b + d.val - 1) i) := by
    constructor
    · intro h i hi
      rw [← depth_push]
      exact h (i+1) (by omega)
    intro h i hi
    cases i with
    | zero => exact Nat.pos_of_ne_zero hb
    | succ i => rw [depth_push]; exact h _ (by omega)
  unfold held
  rw [if_congr guard (leaf_push w l b d q) rfl, mul_ite, mul_zero]

theorem segment_push (d : Fin (N + 1)) (q : Paths N n) :
    segment w l (push d q) = step w (l+n) 0 d * held w l (d.val - 1) q := by
  have guard : (∀ i < n+1, 0 < i → 0 < depth (push d q) 0 i) ↔
      (∀ i < n, 0 < depth q (d.val - 1) i) := by
    constructor
    · intro h i hi
      have hh := h (i+1) (by omega) (by omega)
      simpa only [depth_push, Nat.zero_add] using hh
    intro h i hi hp
    cases i with
    | zero => omega
    | succ i => rw [depth_push, Nat.zero_add]; exact h _ (by omega)
  unfold segment held
  rw [if_congr guard (leaf_push w l 0 d q) rfl, Nat.zero_add, mul_ite, mul_zero]

theorem held_sum : ∑ q : Paths N n, held w l b q = run w N l n b := by
  induction n generalizing b with
  | zero =>
    simp [held, leaf, raw, depth, run]
  | succ n ih =>
    by_cases h : b = 0
    · subst b
      have bad (q : Paths N (n + 1)) : ¬ ∀ i < n + 1, 0 < depth q 0 i :=
        fun hh => (lt_irrefl 0) (hh 0 (by omega))
      rw [run, if_pos rfl]
      exact sum_eq_zero fun q _ => if_neg (bad q)
    rw [push_sum, run, if_neg h]
    simp only [held_push w l b _ _ h, ← mul_sum, ih]
    exact Fin.sum_univ_eq_sum_range
      (fun d => step w (l + n) b d * run w N l n (b + d - 1)) _

theorem segment_sum : ∑ q : Paths N (n+1), segment w l q = piece w N l n := by
  rw [push_sum]
  simp only [segment_push, ← mul_sum, held_sum, piece]
  exact Fin.sum_univ_eq_sum_range
    (fun d => step w (l+n) 0 d * run w N l n (d - 1)) _

theorem leaf_sum (hn : n ≤ N) : ∑ q : Paths N n, leaf w l b q = resume w N l n b := by
  induction n generalizing b with
  | zero => simp [resume, leaf, depth, raw, product, run]
  | succ n ih =>
    rw [push_sum]
    simp only [leaf_push, ← mul_sum, ih _ (by omega)]
    rw [Fin.sum_univ_eq_sum_range
      (fun d => step w (l+n) b d * resume w N l n (b + d - 1)) (N + 1)]
    by_cases h : b = 0
    · subst b
      rw [restart]
      exact next_step w N l n _ hn (by omega) (resume_eq w N l n (by omega))
    exact (extend w N l _ _ h).symm

theorem product_sum (hn : n ≤ N) :
    ∑ q : Paths N n, leaf w l 0 q = product w l n := by
  rw [leaf_sum w l _ hn, restart]

end Scan

end FlagRecovery.Pressure
