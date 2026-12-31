import MahlerCurves.Rank

/-! The parameter family 0,1,t. Parameter labels are actual functions
on sets of parameters. No independence or absence of overlaps is used. -/

noncomputable section
namespace MahlerCurves
open Module Submodule Polynomial
open scoped RealInnerProductSpace Polynomial
variable {m n : ℕ}

abbrev Word (n : ℕ) := Fin n → Fin 3

def code (w : Word n) : Plane n :=
  pair (WithLp.toLp 2 (fun i => if w i = 1 then (1:ℝ) else 0))
       (WithLp.toLp 2 (fun i => if w i = 2 then (1:ℝ) else 0))

@[simp] theorem first_code (w : Word n) (i : Fin n) :
    code w (.inl i) = if w i = 1 then 1 else 0 := rfl

@[simp] theorem second_code (w : Word n) (i : Fin n) :
    code w (.inr i) = if w i = 2 then 1 else 0 := rfl

theorem code_integral (w : Word n) : code w ∈ integral _ := by
  intro i
  cases i with
  | inl i => by_cases h : w i = 1
             · exact ⟨1,by simp [h]⟩
             · exact ⟨0,by simp [h]⟩
  | inr i => by_cases h : w i = 2
             · exact ⟨1,by simp [h]⟩
             · exact ⟨0,by simp [h]⟩

theorem code_injective : Function.Injective (code (n := n)) := by
  intro u v h
  funext i
  have ha := congrArg (fun x : Plane n => x (.inl i)) h
  have hb := congrArg (fun x : Plane n => x (.inr i)) h
  simp only [first_code,second_code] at ha hb
  split_ifs at ha hb <;> norm_num at * <;> omega

def readAt (a t : ℝ) (w : Word n) :=
  (Acol n (code w)).eval a + (Bcol n (code w)).eval a * t

theorem readAt_eq {a t : ℝ} {u v : Word n} :
    readAt a t u = readAt a t v ↔ code u - code v ∈ kernel n a t := by
  rw [kernel_mem,and_iff_right (Submodule.sub_mem _ (code_integral u) (code_integral v)),
    map_sub,map_sub,eval_sub,eval_sub]
  unfold readAt
  constructor <;> intro h <;> linarith

theorem readAt_sum (a t : ℝ) (w : Word n) :
    readAt a t w = ∑ i : Fin n, a ^ (i : ℕ) *
      ((if w i = 1 then 1 else 0) + (if w i = 2 then t else 0)) := by
  unfold readAt Acol Bcol
  simp only [LinearMap.comp_apply,col_formula,eval_finset_sum,eval_monomial,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if w i = 1 then (1:ℝ) else 0) * _ +
    (if w i = 2 then (1:ℝ) else 0) * _ * _ = _
  split_ifs <;> ring

abbrev Region := Set (ℝ × ℝ)

def reading (s : Region) (w : Word n) (z : s) := readAt z.val.1 z.val.2 w

theorem read_of_reading {a t : ℝ} {s : Region} (h : (a,t) ∈ s) {u v : Word n}
    (he : reading s u = reading s v) : readAt a t u = readAt a t v :=
  congrFun he ⟨(a,t),h⟩

end MahlerCurves
