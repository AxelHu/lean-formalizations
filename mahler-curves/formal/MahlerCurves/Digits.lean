import MahlerCurves.Words
import MahlerCurves.Gaussian
import MahlerCurves.Hoeffding

/-! Direct moment bound for the three translation choices. The
midpoint (a + b)/2 works for all of 0,a,b, irrespective of signs. -/

noncomputable section
namespace MahlerCurves
open Real Finset
open scoped RealInnerProductSpace
variable {n : ℕ}

def row (a b : ℝ) (j : Fin 3) :=
  a * (if j = 1 then 1 else 0) + b * (if j = 2 then 1 else 0)

def centre (p : Fin 3 → ℝ) (a b : ℝ) (j : Fin 3) :=
  a * p 1 + b * p 2 - row a b j

theorem row_bound {p : Fin 3 → ℝ} (hp : Law p) (a b : ℝ) :
    ∑ j, p j * exp (centre p a b j) ≤ exp ((a^2+b^2)/4) := by
  let x := fun j => row a b j - (a+b)/2
  have hx (j : Fin 3) : x j ^ 2 ≤ (a^2+b^2)/2 := by
    unfold x row
    split_ifs <;> nlinarith [sq_nonneg (a+b),sq_nonneg (a-b)]
  have he (j : Fin 3) : centre p a b j = (∑ k, p k * x k) - x j := by
    simp only [x,mul_sub,sum_sub_distrib,← sum_mul,hp.total]
    have hh : ∑ k, p k * row a b k = a * p 1 + b * p 2 := by
      simp [row,Fin.sum_univ_succ]
      ring
    rw [hh]
    unfold centre
    ring
  simp only [he]
  exact (hp.hoeffding x hx).trans_eq (by congr 1; ring)

def prodLaw (p : Fin n → Fin 3 → ℝ) (w : Word n) := ∏ i, p i (w i)

theorem prod_law {p : Fin n → Fin 3 → ℝ} (hp : ∀ i, Law (p i)) :
    Law (prodLaw p) := by
  refine ⟨fun _ => prod_nonneg fun i _ => (hp i).nn _,?_⟩
  unfold prodLaw
  rw [← Fintype.prod_sum p]
  exact prod_eq_one (fun i _ => (hp i).total)

def meanCode (p : Fin n → Fin 3 → ℝ) : Plane n :=
  pair (WithLp.toLp 2 (fun i => p i 1)) (WithLp.toLp 2 (fun i => p i 2))

theorem centre_formula (p : Fin n → Fin 3 → ℝ) (w : Word n) (v : Plane n) :
    ⟪meanCode p - code w,v⟫ =
      ∑ i, centre (p i) (v (.inl i)) (v (.inr i)) (w i) := by
  refine (EuclideanSpace.inner_eq_star_dotProduct (meanCode p - code w) v).trans ?_
  rw [dotProduct,Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.sub_apply,Pi.star_apply,star_trivial,first_code,second_code]
  unfold centre row
  change v (.inl i) * (p i 1 - _) + v (.inr i) * (p i 2 - _) = _
  ring

theorem laplace_words {p : Fin n → Fin 3 → ℝ} (hp : ∀ i, Law (p i)) :
    Laplace (prodLaw p) code (meanCode p) := by
  intro v
  let a := fun i => v (.inl i)
  let b := fun i => v (.inr i)
  let f := fun (i : Fin n) j => p i j * exp (centre (p i) (a i) (b i) j)
  have he (w : Word n) : prodLaw p w * exp ⟪meanCode p - code w,v⟫ =
      ∏ i, f i (w i) := by
    rw [centre_formula,exp_sum]
    exact (prod_mul_distrib ..).symm
  simp only [he]
  rw [← Fintype.prod_sum f]
  refine (prod_le_prod (fun i _ => sum_nonneg fun j _ =>
    mul_nonneg ((hp i).nn j) (exp_pos _).le) (fun i _ => row_bound (hp i) (a i) (b i))).trans_eq ?_
  rw [← exp_sum,EuclideanSpace.real_norm_sq_eq,Fintype.sum_sum_type]
  simp only [a,b,div_eq_mul_inv,sum_mul,sum_add_distrib,add_mul]

end MahlerCurves
