module
public import TriplePrice.FilteredMinors
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Closing weighted minor bounds on the ground field

Charts use additive offsets a, i.e. the height of x is the minimum of
v((Cx)i)+a_i at nonzero coordinates. Thus a is minus the paper's b.
We work with superlevel sets, so no value at zero is needed.
-/

@[expose] public section
noncomputable section
namespace TriplePrice.Profile
open Matrix
open scoped Matrix

structure Chart (K I : Type*) [Field K] [Fintype I] [DecidableEq I] where
  C : Matrix I I K
  nz : C.det ≠ 0
  a : I → ℝ

namespace Chart

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {w : Value K} {X X' : Chart K I} {Y Y' : Chart K J} {ε p : ℝ} {k : ℕ}

def cut (X : Chart K I) (w : Value K) (x : I → K) (c : ℝ) :=
  ∀ i, (X.C *ᵥ x) i ≠ 0 → c ≤ w.v ((X.C *ᵥ x) i) + X.a i

def includes (X X' : Chart K I) (w : Value K) (ε : ℝ) :=
  ∀ x c, X.cut w x c → X'.cut w x (c - ε)

/-- Test a height inclusion on the columns of the source splitting basis. -/
theorem transition (h : X.includes X' w ε) :
    Filtered w (X'.C * X.C⁻¹) X'.a X.a ε := by
  intro i j hn
  have hh : X.cut w ((X.C⁻¹).col j) (X.a j) := by
    intro l hl
    rw [← col_mul_eq_mulVec_col, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr X.nz),
      col_apply, Matrix.one_apply] at hl ⊢
    split at hl
    · rename_i e
      simp [e, w.one]
    exact (hl rfl).elim
  exact h _ _ hh i hn

def bound (w : Value K) (X : Chart K I) (Y : Chart K J)
    (F : Matrix J I K) (k : ℕ) (p : ℝ) :=
  Lower w (Y.C * F * X.C⁻¹) Y.a X.a k p

theorem transport {F : Matrix J I K} (h : bound w X Y F k p)
    (hx : X'.includes X w ε) (hy : Y.includes Y' w ε) :
    bound w X' Y' F k (p - 2 * k * ε) := by
  have h₁ := Lower.left h (transition hy)
  have h₂ := Lower.right h₁ (transition hx)
  have he : (Y'.C * Y.C⁻¹) * (Y.C * F * X.C⁻¹) * (X.C * X'.C⁻¹) =
      Y'.C * F * X'.C⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr Y.nz),
      nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr X.nz)]
  rw [he, show p - k * ε - k * ε = p - 2 * k * ε by ring] at h₂
  exact h₂

/-- Pointwise recovery of every prefix from uniform height approximation.
The approximants can vary with the tolerance. -/
theorem recover {F : Matrix J I K}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (U : Chart K I) (V : Chart K J),
      X.includes U w ε ∧ V.includes Y w ε ∧ bound w U V F k (p - ε)) :
    bound w X Y F k p := by
  intro s t hn
  let q := w.v ((Y.C * F * X.C⁻¹).submatrix s t).det +
    (∑ i, Y.a (s i)) - ∑ i, X.a (t i)
  change p ≤ q
  by_contra! hbad
  have hm : (0 : ℝ) < 1 + 2 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let ε := (p - q) / (1 + 2*k) / 2
  have ht : 0 < ε := half_pos (div_pos (sub_pos.mpr hbad) hm)
  obtain ⟨U, V, hu, hv, hb⟩ := h ε ht
  have he : p - ε - 2 * k * ε ≤ q := transport hb hu hv s t hn
  have he' : ε * (1+2*k) = (p-q)/2 := by
    unfold ε
    rw [div_right_comm, div_mul_cancel₀ _ hm.ne']
  linarith

end Chart
end TriplePrice.Profile
