module

public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Trace

/-!
# The characteristic polynomial and trace of a pth power
-/

@[expose] public section

namespace CommutingLifts.LieVertices.SplitSym
noncomputable section

open Module Polynomial
open scoped Polynomial
open scoped Classical

variable {E I V : Type} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p]

section Matrix

variable [Fintype I] [DecidableEq I]

theorem expand_charmatrix [Nonempty I] (M : Matrix I I E) :
    (expand E p).mapMatrix ((M ^ p).charmatrix) = M.charmatrix ^ p := by
  have h : Commute (Matrix.scalar I (X : E[X])) ((C : E →+* E[X]).mapMatrix M) :=
    Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  rw [Matrix.charmatrix, Matrix.charmatrix,sub_pow_char_of_commute p h,
    ← map_pow, ← map_pow, map_sub]
  congr 1
  · ext i j
    by_cases he : i = j <;> simp [Matrix.scalar_apply,Matrix.diagonal,he]
  ext i j
  simp

theorem charpoly_pow_p (M : Matrix I I E) :
    (M ^ p).charpoly = M.charpoly.map (frobenius E p) := by
  cases isEmpty_or_nonempty I with
  | inl _ => simp
  | inr _ =>
    have hp : Nat.Prime p := Fact.out
    apply expand_injective hp.pos
    rw [← map_expand, map_frobenius_expand]
    unfold Matrix.charpoly
    rw [AlgHom.map_det,expand_charmatrix,Matrix.det_pow]

theorem trace_matrix_pow_p (M : Matrix I I E) :
    (M ^ p).trace = M.trace ^ p := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    have hp : Nat.Prime p := Fact.out
    simp [Matrix.trace,hp.ne_zero]
  | inr _ =>
    rw [Matrix.trace_eq_neg_charpoly_coeff,Matrix.trace_eq_neg_charpoly_coeff,
      charpoly_pow_p,coeff_map,← frobenius_def,map_neg]

end Matrix

variable [AddCommGroup V] [Module E V] [FiniteDimensional E V]

theorem trace_pow_p (f : End E V) : LinearMap.trace E V (f^p) = LinearMap.trace E V f ^ p := by
  let b := finBasis E V
  rw [LinearMap.trace_eq_matrix_trace E b,LinearMap.trace_eq_matrix_trace E b,
    ← LinearMap.toMatrix_pow,trace_matrix_pow_p]

theorem trace_pow_iterate (f : End E V) (m : ℕ) :
    LinearMap.trace E V (f^(p^m)) = LinearMap.trace E V f ^ (p^m) := by
  induction m with
  | zero => rw [pow_zero,pow_one,pow_one]
  | succ m ih => rw [pow_succ,pow_mul,trace_pow_p,ih,pow_mul]

end
end CommutingLifts.LieVertices.SplitSym
