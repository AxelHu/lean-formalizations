import WordComponents.Square
import WordComponents.Fair
import MahlerCurves.Digits

/-! Independent fair coordinates furnish the Laplace hypothesis used by
the Gaussian comparison. The estimate before weakening has exponent 1/8. -/

noncomputable section
namespace WordComponents
open Polynomial MahlerCurves
open scoped Polynomial RealInnerProductSpace
variable {n : ℕ} {a t b : ℝ} {p : ℤ[X]}

open Real Finset

def mid (n : ℕ) : Plane n := WithLp.toLp 2 (fun _ => 1/2)

def bias (a : ℝ) (j : Bool) := a * (1/2 - bit j)

theorem binary_bound (a : ℝ) : ∑ j, fair j * exp (bias a j) ≤ exp (a^2 / 8) := by
  let f := fun j : Bool => -bias a j
  have hh (j : Bool) : (f j)^2 ≤ a^2 / 4 := by
    cases j <;> norm_num [f,bias,bit] <;> exact le_of_eq (by ring)
  have he : (∑ j, fair j * f j) = 0 := by
    simp [fair,f,bias,bit]
    ring
  simpa only [he,f,sub_neg_eq_add,zero_add,show a^2/4/2 = a^2/8 by ring] using
    fair_law.hoeffding f hh

abbrev AllBits (n : ℕ) := (Fin n ⊕ Fin n) → Bool

def bitPair (n : ℕ) : AllBits n ≃ PairWord n :=
  Equiv.sumArrowEquivProdArrow _ _ _

theorem split_entry (u : AllBits n) (i : Fin n ⊕ Fin n) :
    square (bitPair n u) i = bit (u i) := by
  cases i <;> rfl

theorem square_inner (v : Plane n) (u : AllBits n) :
    ⟪mid n - square (bitPair n u),v⟫ = ∑ i, bias (v i) (u i) := by
  refine (EuclideanSpace.inner_eq_star_dotProduct (mid n - square (bitPair n u)) v).trans ?_
  rw [dotProduct]
  apply sum_congr rfl
  intro i _
  simp only [Pi.star_apply,star_trivial,PiLp.sub_apply,split_entry]
  rfl

theorem square_mgf (v : Plane n) :
    ∑ w : PairWord n, fair w * exp ⟪mid n - square w,v⟫ ≤ exp (‖v‖^2 / 8) := by
  let f := fun (i : Fin n ⊕ Fin n) (j : Bool) => fair j * exp (bias (v i) j)
  have he (u : AllBits n) : fair (bitPair n u) * exp ⟪mid n - square (bitPair n u),v⟫ =
      ∏ i, f i (u i) := by
    rw [square_inner,exp_sum]
    unfold f
    rw [prod_mul_distrib]
    have h : fair (bitPair n u) = ∏ i, fair (u i) := by
      simp [fair,← Fintype.card_congr (bitPair n),AllBits]
    rw [h]
  rw [← Equiv.sum_comp (bitPair n)]
  simp only [he]
  rw [← Fintype.prod_sum f]
  refine (prod_le_prod (fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (fair_pos j).le (exp_pos _).le) (fun i _ => binary_bound (v i))).trans_eq ?_
  rw [← exp_sum,EuclideanSpace.real_norm_sq_eq,sum_div]

theorem square_laplace (n : ℕ) : Laplace fair (square (n := n)) (mid n) := by
  intro v
  exact (square_mgf v).trans (exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))

end WordComponents
