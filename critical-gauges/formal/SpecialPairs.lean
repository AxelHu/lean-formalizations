import ShuffleDensity
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.Ring

/-! Density for the actual real special linear group. -/
noncomputable section
open Set Matrix
open scoped commutatorElement
namespace Critical.Shuffle

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev SLg (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix.SpecialLinearGroup n ℝ

def entries (x : SLg n) (p : n × n) := x p.1 p.2

omit [Fintype n] in
theorem Regular.sum {X I : Type*} {a : X → I → ℝ}
    (s : Finset n) (f : n → X → ℝ) (h : ∀ i, Regular a (f i)) :
    Regular a (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.const (c := a) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i) ih

theorem sl_translates : Translates (entries (n := n)) := by
  constructor
  · rintro b ⟨i,j⟩
    change Regular entries (fun x : SLg n => ∑ k, b i k * x k j)
    exact Regular.sum (a := entries (n := n)) Finset.univ (fun k (x : SLg n) => b i k * x k j)
      (fun k => .mul (.const _) (.coord (k,j)))
  · rintro b ⟨i,j⟩
    change Regular entries (fun x : SLg n => ∑ k, x i k * b k j)
    exact Regular.sum (a := entries (n := n)) Finset.univ (fun k (x : SLg n) => x i k * b k j)
      (fun k => .mul (.coord (i,k)) (.const _))

def pivot (i j : n) (a : ℝ) (k : n) :=
  if k = i then a else if k = j then a⁻¹ else 1

theorem pivot_det (i j : n) (h : i ≠ j) {a : ℝ} (ha : a ≠ 0) :
    (diagonal (pivot i j a)).det = 1 := by
  have eq : pivot i j a = fun k => (if k = i then a else 1) *
      (if k = j then a⁻¹ else 1) := by
    funext k
    by_cases e : k = i
    · simp [e,pivot,h]
    · simp [e,pivot]
  rw [det_diagonal,eq,Finset.prod_mul_distrib]
  simp [ha]

def shear (i j : n) (h : i ≠ j) (a : ℝ) : SLg n :=
  ⟨transvection i j a,det_transvection_of_ne i j h a⟩

theorem scale_shear (i j : n) (h : i ≠ j) (y : ℝ) :
    diagonal (pivot i j 2) * transvection i j y =
    transvection i j (4*y) * diagonal (pivot i j 2) := by
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases u : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := u
    simp [pivot,h,h.symm,transvection]
    ring
  · have e : ¬(i = a ∧ j = b) := fun v => u ⟨v.1.symm, v.2.symm⟩
    simp only [transvection, Matrix.add_apply, Matrix.single_apply, e, if_false,
      add_zero, one_apply]
    by_cases w : a = b
    · subst b
      simp
    · simp [w]

theorem shear_mem (i j : n) (h : i ≠ j) (x : ℝ) :
    shear i j h x ∈ commutator (SLg n) := by
  let d : SLg n := ⟨diagonal (pivot i j 2),pivot_det i j h (by norm_num)⟩
  let t := shear i j h (x/3)
  have e : d*t = shear i j h x * t * d := by
    apply Subtype.ext
    change diagonal (pivot i j 2) * transvection i j (x/3) =
      transvection i j x * transvection i j (x/3) * diagonal (pivot i j 2)
    rw [transvection_mul_transvection_same i j h,scale_shear i j h]
    rw [show 4*(x/3) = x+x/3 by ring]
  have r : ⁅d,t⁆ = shear i j h x := by
    rw [commutatorElement_def,e,mul_inv_cancel_right,mul_inv_cancel_right]
  rw [← r,commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

set_option linter.unusedSimpArgs false in
theorem pivot_shears (i j : n) (h : i ≠ j) {x : ℝ} (hx : x ≠ 0) :
    diagonal (pivot i j x) =
    transvection i j (x-1) * (transvection j i 1 *
      (transvection i j (x⁻¹-1) * transvection j i (-x))) := by
  rw [← Matrix.mul_one (transvection j i (-x))]
  ext a b
  rcases eq_or_ne a i with rfl | hi
  · simp only [transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ h, transvection_mul_apply_of_ne _ _ _ _ h.symm,
      diagonal_apply, pivot, one_apply, if_true, eq_self_iff_true]
    split_ifs <;> grind
  rcases eq_or_ne a j with rfl | hj
  · simp only [transvection_mul_apply_same,
      transvection_mul_apply_of_ne _ _ _ _ h, transvection_mul_apply_of_ne _ _ _ _ h.symm,
      diagonal_apply, pivot, one_apply, if_true, eq_self_iff_true]
    split_ifs <;> grind
  simp only [transvection_mul_apply_of_ne _ _ _ _ hi,transvection_mul_apply_of_ne _ _ _ _ hj,
    diagonal_apply, pivot, one_apply, if_neg hi, if_neg hj]
end Critical.Shuffle
