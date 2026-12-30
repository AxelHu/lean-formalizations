import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ### PhaseLetters -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! The explicit matrices, first before and then after clearing denominators.
The two residues and all calculations below pertain to the original
two letters. No assumptions on other products are needed. -/

abbrev Mat (R : Type) := Matrix (Fin 3) (Fin 3) R

def base : Mat ℝ := Matrix.diagonal ![1,5/6,75/101]

def letter : Bool → Mat ℝ
  | false => base
  | true => base + ((1000001 : ℝ)⁻¹) •
    Matrix.vecMulVec ![5,1,1] ![1,5,5]

def integer : Bool → Mat ℤ
  | false => !![606000606, 0, 0; 0, 505000505, 0; 0, 0, 450000450]
  | true => !![606003636, 15150, 15150; 606, 505003535, 3030; 606, 3030, 450003480]

def cast (R : Type) [CommRing R] : Mat ℤ →+* Mat R := (Int.castRingHom R).mapMatrix

theorem cast_entry {R : Type} [CommRing R] (m : Mat ℤ) (i j : Fin 3) :
    cast R m i j = (m i j : R) := rfl

theorem scaled (b : Bool) :
    cast ℝ (integer b) = (606000606 : ℝ) • letter b := by
  ext i j
  rw [cast_entry]
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [letter, base, integer, Matrix.diagonal_apply, Matrix.vecMulVec, Fin.ext_iff]

theorem positive (b : Bool) : 0 < (letter b).det := by
  have e (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl
  rw [Matrix.det_fin_three]
  cases b <;> norm_num [base, letter, Matrix.vecMulVec, Matrix.diagonal_apply,
    e, Fin.ext_iff]

abbrev Field5 := ZMod 5

def residue (b : Bool) : Mat Field5 :=
  !![1,0,0; (if b then 1 else 0),0,0; (if b then 1 else 0),0,0]

theorem mod_five (b : Bool) : cast Field5 (integer b) = residue b := by
  ext i j
  rw [cast_entry]
  cases b <;> fin_cases i <;> fin_cases j <;> decide

theorem keep_first (a b : Bool) : residue a * residue b = residue a := by
  cases a <;> cases b <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> decide

end PlaneWord
end

/-! ### PhaseWord -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Products over the reals, and a reduction argument that distinguishes
projective classes even for words of different lengths. -/

def product (w : List Bool) := (w.map letter).prod

def cleared (w : List Bool) := (w.map integer).prod

theorem product_cons (a : Bool) (w : List Bool) :
    product (a :: w) = letter a * product w := by simp [product]

theorem cleared_cons (a : Bool) (w : List Bool) :
    cleared (a :: w) = integer a * cleared w := by simp [cleared]

theorem clear_product (w : List Bool) :
    cast ℝ (cleared w) = ((606000606 : ℝ)^w.length) • product w := by
  induction w with
  | nil => simp [cleared, product]
  | cons a w ih =>
    rw [cleared_cons, map_mul, scaled, ih, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← product_cons, List.length_cons, pow_succ']

theorem first (a : Bool) (w : List Bool) :
    cast Field5 (cleared (a :: w)) = residue a := by
  induction w generalizing a with
  | nil => simp [cleared, mod_five]
  | cons b w ih =>
    rw [cleared_cons, map_mul, mod_five, ih, keep_first]

theorem top_one (w : List Bool) : cast Field5 (cleared w) 0 0 = 1 := by
  cases w with
  | nil => simp [cleared]
  | cons a l => rw [first]; rfl

theorem top_ne (w : List Bool) : product w 0 0 ≠ 0 := by
  intro he
  have h := congrFun (congrFun (clear_product w) 0) 0
  rw [cast_entry, Matrix.smul_apply, he, smul_zero] at h
  have hz : cleared w 0 0 = 0 := by exact_mod_cast h
  have hu := top_one w
  rw [cast_entry, hz, Int.cast_zero] at hu
  exact (show (0 : Field5) ≠ 1 by decide) hu

def SameRatios (v w : List Bool) : Prop :=
  ∀ i j, product v i j * product w 0 0 = product w i j * product v 0 0

theorem same_residue {v w : List Bool} (h : SameRatios v w) :
    cast Field5 (cleared v) = cast Field5 (cleared w) := by
  ext i j
  have hr :
      cast ℝ (cleared v) i j * cast ℝ (cleared w) 0 0 =
      cast ℝ (cleared w) i j * cast ℝ (cleared v) 0 0 := by
    rw [clear_product, clear_product]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, h, mul_comm ((606000606 : ℝ) ^ v.length),
      ← mul_mul_mul_comm]
  simp only [cast_entry] at hr
  have hz : cleared v i j * cleared w 0 0 = cleared w i j * cleared v 0 0 :=
    by exact_mod_cast hr
  have hc := congrArg (Int.castRingHom Field5) hz
  rw [map_mul, map_mul] at hc
  change cast Field5 (cleared v) i j * cast Field5 (cleared w) 0 0 =
      cast Field5 (cleared w) i j * cast Field5 (cleared v) 0 0 at hc
  rwa [top_one, top_one, mul_one, mul_one] at hc

end PlaneWord
end

/-! ### PhaseRecover -/

noncomputable section

open scoped Classical Matrix

namespace PlaneWord

/-! Freeness up to an arbitrary real scalar. A matrix divided by its
top left entry is a canonical observation of its projective class. -/

theorem not_identity (b : Bool) : residue b ≠ 1 := by
  intro h
  have bad := congrFun (congrFun h 1) 1
  change (0 : Field5) = (1 : Mat Field5) 1 1 at bad
  exact (show (0 : Field5) ≠ 1 by decide) (bad.trans (Matrix.one_apply_eq 1))

theorem separated {a b : Bool} (h : residue a = residue b) : a = b := by
  have e := congrFun (congrFun h 1) 0
  cases a <;> cases b <;> first | rfl | exact False.elim (by revert e; decide)

theorem ratios_of_scalar {v w : List Bool} {c : ℝ} (h : product v = c • product w) :
    SameRatios v w := by
  intro i j
  rw [h, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem scalar_of_ratios {v w : List Bool} (h : SameRatios v w) :
    product v = (product v 0 0 / product w 0 0) • product w := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (top_ne _)]
  rw [h, mul_comm]

theorem projective_free {v w : List Bool} (h : SameRatios v w) : v = w := by
  have hr := same_residue h
  revert hr
  induction v generalizing w with
  | nil =>
    intro hr
    cases w with
    | nil => rfl
    | cons b w =>
      rw [first] at hr
      exact (not_identity b (by simpa [cleared] using hr.symm)).elim
  | cons a v ih =>
    intro hr
    rw [first] at hr
    cases w with
    | nil => exact (not_identity a (by simpa [cleared] using hr)).elim
    | cons b w =>
      rw [first] at hr
      obtain rfl := separated hr
      have hx := scalar_of_ratios h
      let c := product (a :: v) 0 0 / product (a :: w) 0 0
      have hb : product v = c • product w := by
        have hz : letter a * product v = c • (letter a * product w) := hx
        have hn := congrArg (fun x : Mat ℝ => (letter a)⁻¹ * x) hz
        dsimp only at hn
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (positive a).ne'),
          Matrix.one_mul, Matrix.one_mul] at hn
        exact hn
      have hs := ratios_of_scalar hb
      exact congrArg (List.cons a) (ih hs (same_residue hs))

def projective (w : List Bool) := (product w 0 0)⁻¹ • product w

theorem class_iff (v w : List Bool) :
    projective v = projective w ↔ ∃ c : ℝ, c ≠ 0 ∧ product v = c • product w := by
  constructor
  · intro h
    refine ⟨product v 0 0 * (product w 0 0)⁻¹, mul_ne_zero (top_ne v)
      (inv_ne_zero (top_ne w)), ?_⟩
    rw [mul_smul, ← show projective w = (product w 0 0)⁻¹ • product w from rfl, ← h, projective,
      smul_smul, mul_inv_cancel₀ (top_ne v), one_smul]
  rintro ⟨_, _, h⟩
  rw [projective_free (ratios_of_scalar h)]

theorem class_injective : Function.Injective projective := by
  intro v w h
  obtain ⟨_, _, h'⟩ := (class_iff v w).mp h
  exact projective_free (ratios_of_scalar h')

end PlaneWord
end
