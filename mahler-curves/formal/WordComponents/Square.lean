import WordComponents.PairWords
import MahlerCurves.Words

/-! Square-alphabet displacement vectors and the point relation lattice. -/

noncomputable section
namespace WordComponents
open Polynomial MahlerCurves
open scoped Polynomial RealInnerProductSpace
variable {n : ℕ} {a t b : ℝ} {p : ℤ[X]}

def bitColumn (w : Bits n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (bit (w i) : ℝ))

def square (w : PairWord n) : Plane n := pair (bitColumn w.1) (bitColumn w.2)

theorem square_integral (w : PairWord n) : square w ∈ integral _ := by
  intro i
  cases i with
  | inl i => exact ⟨bit (w.1 i),rfl⟩
  | inr i => exact ⟨bit (w.2 i),rfl⟩

theorem square_eval (a t : ℝ) (w : PairWord n) :
    readAt a t w = (Acol n (square w)).eval a + (Bcol n (square w)).eval a * t := by
  rw [readAt,mul_comm]
  simp only [Acol,Bcol,LinearMap.comp_apply,col_formula,eval_finset_sum,eval_monomial]
  simp only [val,bitsPoly,map_sum,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq]
  rfl

theorem square_rel {u v : PairWord n} :
    readAt a t u = readAt a t v ↔ square u - square v ∈ kernel n a t := by
  rw [kernel_mem,and_iff_right (Submodule.sub_mem _ (square_integral u) (square_integral v)),
    map_sub,map_sub,eval_sub,eval_sub,square_eval,square_eval]
  constructor <;> intro h <;> linarith

theorem square_diff (a t : ℝ) (u v : PairWord n) :
    readAt a t u - readAt a t v = (Acol n (square u - square v)).eval a +
      (Bcol n (square u - square v)).eval a * t := by
  rw [map_sub,map_sub,eval_sub,eval_sub,square_eval,square_eval]
  ring

end WordComponents
