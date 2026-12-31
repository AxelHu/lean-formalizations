import MahlerCurves.Arrays
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Passing between coefficient arrays and polynomial equations. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

def col (n : ℕ) : Column n →ₗ[ℝ] ℝ[X] where
  toFun x := ∑ i : Fin n, monomial (i : ℕ) (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (monomial (i : ℕ)) c (x i)

theorem col_formula (x : Column n) :
    col n x = ∑ i : Fin n, monomial (i : ℕ) (x i) := rfl

@[simp] theorem col_coeff (x : Column n) (i : Fin n) :
    (col n x).coeff (i : ℕ) = x i := by
  rw [col_formula,finset_sum_coeff]
  simp [coeff_monomial,Fin.val_inj]

theorem col_high (x : Column n) {i : ℕ} (h : n ≤ i) :
    (col n x).coeff i = 0 := by
  rw [col_formula,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  exact coeff_monomial.trans (if_neg ((j.isLt.trans_le h).ne))

theorem col_degree (x : Column n) : (col n x).degree < (n : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr (fun _ h => col_high x h)

theorem col_injective (n : ℕ) : Function.Injective (col n) := by
  intro x y h
  ext i
  exact (col_coeff x i).symm.trans ((congrArg (fun p : ℝ[X] => p.coeff (i : ℕ)) h).trans
    (col_coeff y i))

theorem col_integer {x : Column n} (hx : x ∈ integral _) :
    ∃ f : ℤ[X], f.map (Int.castRingHom ℝ) = col n x := by
  change ∀ i, ∃ z : ℤ, x i = (z : ℝ) at hx
  choose z hz using hx
  refine ⟨∑ i : Fin n, monomial (i : ℕ) (z i),?_⟩
  ext j
  rw [coeff_map, col_formula, finset_sum_coeff,finset_sum_coeff]
  simp [coeff_monomial,hz]

def Acol (n : ℕ) : Plane n →ₗ[ℝ] ℝ[X] := (col n).comp (fstC n)
def Bcol (n : ℕ) : Plane n →ₗ[ℝ] ℝ[X] := (col n).comp (sndC n)

theorem AB_zero {x : Plane n} (ha : Acol n x = 0) (hb : Bcol n x = 0) : x = 0 := by
  have h₁ : fstC n x = 0 := col_injective n ((show col n _ = 0 from ha).trans (map_zero _).symm)
  have h₂ : sndC n x = 0 := col_injective n ((show col n _ = 0 from hb).trans (map_zero _).symm)
  rw [← pair_fst_snd x,h₁,h₂]
  ext i
  cases i <;> rfl

/-- The lattice of true word differences at the specified point. -/
def kernel (n : ℕ) (x y : ℝ) : Submodule ℤ (Plane n) where
  carrier := {v | v ∈ integral _ ∧
    (Acol n v).eval x + (Bcol n v).eval x * y = 0}
  zero_mem' := ⟨zero_mem _,by simp⟩
  add_mem' := by
    rintro v w ⟨hv,hv'⟩ ⟨hw,hw'⟩
    refine ⟨add_mem hv hw,?_⟩
    rw [map_add,map_add,eval_add,eval_add,add_mul,add_add_add_comm,hv',hw',add_zero]
  smul_mem' := by
    rintro c v ⟨hv,hv'⟩
    refine ⟨Submodule.smul_mem _ _ hv,?_⟩
    rw [← Int.cast_smul_eq_zsmul ℝ,map_smul,map_smul,eval_smul,eval_smul,smul_eq_mul,
      smul_eq_mul,mul_assoc,← mul_add,hv',mul_zero]

theorem kernel_mem {x y : ℝ} {v : Plane n} :
    v ∈ kernel n x y ↔ v ∈ integral _ ∧
    (Acol n v).eval x + (Bcol n v).eval x * y = 0 := Iff.rfl

theorem kernel_integral (n : ℕ) (x y : ℝ) : IntPairing (kernel n x y) :=
  (integral_form _).down fun _ hv => (kernel_mem.mp hv).1

end MahlerCurves
