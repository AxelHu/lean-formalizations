import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Bounds.Basic

/-!
A three-dimensional example. The two point columns have costs 4,7.
The two flag columns have costs 3,5. The first point and flag columns
are parallel, as are the second pair. The two classes are independent.
-/

namespace FlagRecovery.TwoPairs

structure Allocation where
  p : ℝ
  q : ℝ
  u : ℝ
  v : ℝ

namespace Allocation

def feasible (x : Allocation) : Prop :=
  0 ≤ x.p ∧ 0 ≤ x.q ∧ 0 ≤ x.u ∧ 0 ≤ x.v ∧
  x.p+x.u ≤ 1 ∧ x.q+x.v ≤ 1 ∧
  4*x.p+7*x.q+3*x.u+5*x.v ≤ 9 ∧ 3*x.u+5*x.v ≤ 4

noncomputable def total (x : Allocation) := x.p+x.q+x.u+x.v

end Allocation

noncomputable def offer (A B : ℝ) : ℝ :=
  A*9 + (B-A)*4 + max (max 0 (1-4*A)) (1-3*B) + max (max 0 (1-7*A)) (1-5*B)

theorem one_class {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) (a b : ℝ) :
    x*a+y*b ≤ max (max 0 a) b := by
  have a₁ : a ≤ max (max 0 a) b := (le_max_right _ _).trans (le_max_left _ _)
  have b₁ := le_max_right (max 0 a) b
  have g : 0 ≤ max (max 0 a) b := (le_max_left _ _).trans (le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_left a₁ hx, mul_le_mul_of_nonneg_left b₁ hy,
    mul_le_mul_of_nonneg_right h g]

theorem weak {x : Allocation} (h : x.feasible) {A B : ℝ} (a : 0 ≤ A) (b : A ≤ B) :
    x.total ≤ offer A B := by
  obtain ⟨xp,xq,xu,xv,h₁,h₂,j,cap⟩ := h
  unfold Allocation.total offer
  linarith only [one_class xp xu h₁ (1-4*A) (1-3*B), one_class xq xv h₂ (1-7*A) (1-5*B),
    mul_le_mul_of_nonneg_left j a, mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr b)]

noncomputable def witness : Allocation := ⟨1,1/7,0,4/5⟩

theorem primal : witness.feasible ∧ witness.total = 68/35 := by
  norm_num [witness,Allocation.feasible,Allocation.total]

theorem dual : offer (1/7) (1/5) = 68/35 := by
  norm_num [offer,max_def]

theorem optimal :
    IsGreatest {d | ∃ x : Allocation, x.feasible ∧ x.total = d} (68/35) ∧
    IsLeast {d | ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ offer A B = d} (68/35) := by
  constructor
  · refine ⟨⟨witness,primal⟩,?_⟩
    rintro _ ⟨x,h,rfl⟩
    exact (weak h (A := 1/7) (B := 1/5) (by norm_num) (by norm_num)).trans_eq dual
  · refine ⟨⟨1/7,1/5,by norm_num,by norm_num,dual⟩,?_⟩
    rintro _ ⟨A,B,h,k,rfl⟩
    exact primal.2.ge.trans (weak primal.1 h k)

theorem unique {x : Allocation} (h : x.feasible) (value : x.total = 68/35) :
    x = witness := by
  obtain ⟨hp,hq,hu,hv,h₁,h₂,j,cap⟩ := h
  unfold Allocation.total at value
  have e : x.u = 0 := by linarith only [hu,h₁,j,cap,value]
  have u : x.p = 1 := by linarith only [h₁,e,j,cap,value]
  have v : x.v = 4/5 := by linarith only [u,e,j,cap,value]
  have q : x.q = 1/7 := by linarith only [u,v,e,value]
  cases x
  simp only at e u v q
  simp [witness,e,u,v,q]

theorem unique_prices {A B : ℝ} (h : offer A B = 68/35) :
    A = 1/7 ∧ B = 1/5 := by
  have u : 1-4*A ≤ max (max 0 (1-4*A)) (1-3*B) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have v : 1-7*A ≤ max (max 0 (1-7*A)) (1-5*B) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have w : 0 ≤ max (max 0 (1-7*A)) (1-5*B) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have y := le_max_right (max 0 (1-7*A)) (1-5*B)
  unfold offer at h
  constructor <;> linarith only [u,v,w,y,h]

/-- Both sides attain, and all maximizers and minimizers are determined. -/
theorem certificate :
    (IsGreatest {d | ∃ x : Allocation, x.feasible ∧ x.total = d} (68/35) ∧
     IsLeast {d | ∃ A B : ℝ, 0 ≤ A ∧ A ≤ B ∧ offer A B = d} (68/35)) ∧
    (∀ x : Allocation, x.feasible → x.total = 68/35 → x = witness) ∧
    (∀ A B : ℝ, offer A B = 68/35 → A = 1/7 ∧ B = 1/5) :=
  ⟨optimal, fun _ => unique, fun _ _ => unique_prices⟩

end FlagRecovery.TwoPairs
