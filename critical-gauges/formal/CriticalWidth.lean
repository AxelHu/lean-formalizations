import BranchMass

/-! Uniform distortion on the binary tree. We use the (0,0)-entry
of the linear part, so that a final 0 multiplies the width by 3/5 exactly. -/

noncomputable section
namespace Critical.Cantor.Walk
open Quad

abbrev Path := List Bool

def first : Point := ![1,0,0]

def size (w : Path) := word w first 0 - word w 0 0

@[simp] theorem size_nil : size [] = 1 := by norm_num [size,word,first]

def Cone (x y : Point) :=
  0 ≤ x 0-y 0 ∧ 0 ≤ x 1-y 1 ∧ 0 ≤ x 2-y 2 ∧
  x 1-y 1 ≤ x 0-y 0 ∧ x 2-y 2 ≤ x 0-y 0

theorem column {x y : Point} (h : Cone x y) (w : Path) : Cone (word w x) (word w y) := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    cases i <;> norm_num [word,branch,Cone,left,right,drift] <;>
      repeat' apply And.intro
    all_goals linarith

theorem rows (w : Path) :
    ∃ a b c : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 ≤ c ∧ b ≤ a ∧ c ≤ a ∧
      ∀ x y, word w x 0 - word w y 0 =
        a*(x 0-y 0)+b*(x 1-y 1)+c*(x 2-y 2) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    intro x y
    simp [word]
  | append_singleton w i ih =>
    obtain ⟨a,b,c,pa,pb,pc,ba,ca,h⟩ := ih
    simp only [append,Function.comp_apply,h]
    cases i
    · refine ⟨3*a/5,b/2,45*c/101,by positivity,by positivity,by positivity,
        by linarith,by linarith,?_⟩
      intro x y
      norm_num [word,branch,left]
      ring
    · let e := (5*a+b+c)*(3/5000005)
      have ep : 0 ≤ e := by unfold e; positivity
      refine ⟨3*a/5+e,b/2+5*e,45*c/101+5*e,by positivity,by positivity,by positivity,
        by unfold e; linarith,by unfold e; linarith,?_⟩
      intro x y
      norm_num [word,branch,right,drift,e]
      ring

theorem top_row (w : Path) :
    ∃ b c : ℝ, 0 < size w ∧ 0 ≤ b ∧ 0 ≤ c ∧ b ≤ size w ∧ c ≤ size w ∧
      ∀ x y, word w x 0 - word w y 0 =
        size w*(x 0-y 0)+b*(x 1-y 1)+c*(x 2-y 2) := by
  obtain ⟨a,b,c,pa,pb,pc,ba,ca,h⟩ := rows w
  have eq : size w = a := by simp [size,h,first]
  rw [eq]
  exact ⟨b,c,pa,pb,pc,ba,ca,h⟩

theorem size_pos (w : Path) : 0 < size w := by
  obtain ⟨_,_,p,_⟩ := top_row w
  exact p

theorem distortion (u v : Path) :
    size u * size v ≤ size (u++v) ∧ size (u++v) ≤ 3*(size u * size v) := by
  obtain ⟨b,c,pa,pb,pc,ba,ca,h⟩ := top_row u
  obtain ⟨a,d,e,l,m⟩ := column (show Cone first 0 by norm_num [Cone,first]) v
  change 0 ≤ size v at a
  change _ ≤ size v at l m
  have h₁ := mul_le_mul ba l d pa.le
  have h₂ := mul_le_mul ca m e pa.le
  have eq : size (u++v) = size u * size v + b*(word v first 1-word v 0 1) +
      c*(word v first 2-word v 0 2) := by
    unfold size
    rw [append,Function.comp_apply,Function.comp_apply,h]
    rfl
  rw [eq]
  constructor <;> linarith only [h₁,h₂,mul_nonneg pb d,mul_nonneg pc e]

theorem size_left (w : Path) : size (w++[false]) = size w * (3/5) := by
  obtain ⟨b,c,_,_,_,_,_,h⟩ := top_row w
  rw [size,append,Function.comp_apply,Function.comp_apply,h]
  norm_num [word,branch,left,first]

theorem size_step (w : Path) (i : Bool) :
    size w * (3/5) ≤ size (w++[i]) ∧ size (w++[i]) ≤ size w * (61/100) := by
  have p := size_pos w
  cases i
  · rw [size_left]
    exact ⟨le_rfl,by linarith⟩
  obtain ⟨b,c,_,pb,pc,ba,ca,h⟩ := top_row w
  have eq : size (w++[true]) = word w (right first) 0 - word w (right 0) 0 := by
    rw [size,append]
    rfl
  rw [eq,h]
  norm_num [first,right,drift]
  constructor <;> linarith

theorem height (w : Path) (i : Fin 3) : word w 1 i - word w 0 i ≤ 3*size w := by
  obtain ⟨b,c,_,_,_,ba,ca,h⟩ := top_row w
  obtain ⟨_,_,_,u,v⟩ := column (show Cone 1 0 by norm_num [Cone]) w
  have s := h 1 0
  simp only [Pi.one_apply,Pi.zero_apply,sub_zero,mul_one] at s
  fin_cases i <;> linarith!

theorem diameter (w : Path) (x y : Point) :
    dist (word w x) (word w y) ≤ 3*size w*dist x y := by
  rw [dist_pi_le_iff']
  intro i
  obtain ⟨a,b,c,t,pa,pb,pc,_,h⟩ := coords w i
  have s := height w i
  have e (z : Point) : word w z i = row a b c t z := congrFun h z
  rw [e,e] at s
  simp only [row,Pi.one_apply,Pi.zero_apply,mul_one,mul_zero] at s
  have le : a+b+c ≤ 3*size w := by linarith
  rw [Real.dist_eq,e,e,row,row]
  have co (j : Fin 3) (d : ℝ) (hd : 0 ≤ d) :
      |d*(x j-y j)| ≤ d*dist x y := by
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (coord x y j)) hd
  apply le_trans _ (mul_le_mul_of_nonneg_right le dist_nonneg)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (co 0 a pa),abs_le.mp (co 1 b pb),
    abs_le.mp (co 2 c pc)]

end Critical.Cantor.Walk
