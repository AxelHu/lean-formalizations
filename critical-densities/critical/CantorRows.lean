import CantorPins

/-! Four initial slope tests on an arbitrary cylinder. The same linear
combination of the four slopes is positive for each squared coordinate,
irrespective of the centre and of the length of the cylinder word. -/

noncomputable section
namespace Critical.Cantor

def branch : Bool → Point → Point
  | false => left
  | true => right

def word : List Bool → Point → Point
  | [] => id
  | i :: w => branch i ∘ word w

def row (a b c t : ℝ) (x : Point) : ℝ := a * x 0 + b * x 1 + c * x 2 + t

def PositiveRow (g : Point → ℝ) : Prop :=
  ∃ a b c t : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a + b + c ∧ g = row a b c t

theorem PositiveRow.step {g : Point → ℝ} (p : PositiveRow g) (i : Bool) :
    PositiveRow (g ∘ branch i) := by
  obtain ⟨a,b,c,t,ha,hb,hc,total,rfl⟩ := p
  cases i
  · refine ⟨3*a/5,b/2,45*c/101,t,by positivity,by positivity,by positivity,
      by linarith,?_⟩
    funext x
    simp only [Function.comp_apply,branch,left,row,Matrix.cons_val_zero,
      Matrix.cons_val_one,third]
    ring
  · let e := (5*a+b+c)*r
    have he : 0 ≤ e := by unfold e r; positivity
    refine ⟨3*a/5+e,b/2+5*e,45*c/101+5*e,a+b+c+t,
      by positivity,by positivity,by positivity,by linarith,?_⟩
    funext x
    simp only [Function.comp_apply,branch,right,row,Matrix.cons_val_zero,
      Matrix.cons_val_one,third,drift,e,r]
    ring

theorem PositiveRow.extend (w : List Bool) {g : Point → ℝ} (p : PositiveRow g) :
    PositiveRow (g ∘ word w) := by
  induction w generalizing g with
  | nil => exact p
  | cons i w ih => exact ih (p.step i)

theorem coords (w : List Bool) (i : Fin 3) : PositiveRow (fun x => word w x i) := by
  apply PositiveRow.extend w (g := fun x => x i)
  fin_cases i
  · exact ⟨1,0,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by funext x; simp [row]⟩
  · exact ⟨0,1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by funext x; simp [row]⟩
  · exact ⟨0,0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by funext x; simp [row]⟩

def score (d : ℝ) (u : ℕ → ℝ) :=
  u 2 - (1/2 + 45/101) * u 1 + (1/2)*(45/101) * u 0 -
    (3/5 + 5*r)*(3/5 - 1/2)*(3/5 - 45/101)*d

def evaluated (a b c t z : ℝ) (n : ℕ) : ℝ :=
  2*(a*(3/5)^n + b*(1/2)^n + c*(45/101)^n + t - z) *
    (a*((3/5)^n*(3/5+5*r)) + b*((1/2)^n*r) + c*((45/101)^n*r))

theorem positive_score (a b c t z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 0 < a+b+c) :
    0 < score (2*(t-z)*a) (evaluated a b c t z) := by
  have p : 0 < (a+b+c)^2 := sq_pos_of_pos h
  unfold score evaluated r
  linarith only [p,sq_nonneg a,sq_nonneg b,sq_nonneg c,
    mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hc]

variable {K : Set Point} {f g : Point → ℝ}

def Tested (K : Set Point) (f : Point → ℝ) : Prop :=
  ∃ (d : ℝ) (u : ℕ → ℝ), 0 < score d u ∧ (∃ v, Leading K f v d) ∧
    ∀ n, ∃ v, Leading K (f ∘ shrink n ∘ right) v (u n)

theorem Tested.add (hf : Tested K f) (hg : Tested K g) :
    Tested K (fun x => f x + g x) := by
  obtain ⟨d,u,pu,⟨v,hv⟩,ht⟩ := hf
  obtain ⟨e,w,pw,⟨b,hb⟩,hr⟩ := hg
  refine ⟨d+e,fun n => u n + w n,?_,⟨_,hv.add hb⟩,?_⟩
  · unfold score at *
    linarith only [pu,pw]
  · intro n
    obtain ⟨_,p⟩ := ht n
    obtain ⟨_,q⟩ := hr n
    exact ⟨_,p.add q⟩

theorem PositiveRow.square (k : Attractor K) (p : PositiveRow g) (z : ℝ) :
    Tested K (fun x => (g x - z)^2) := by
  obtain ⟨a,b,c,t,ha,hb,hc,total,rfl⟩ := p
  refine ⟨_,_,positive_score a b c t z ha hb hc total,?_,?_⟩
  · have h := ((((Leading.first k).multiple a).add
      ((Leading.second k).multiple b)).add ((Leading.last k).multiple c)).add
        (Leading.const t)
    simp only [mul_zero,mul_one,zero_add,add_zero] at h
    exact ⟨_,h.square z⟩
  · intro n
    have h := (((((row₀ k).multiple ((3/5)^n)).multiple a).add
      (((row₁ k).multiple ((1/2)^n)).multiple b)).add
        (((row₂ k).multiple ((45/101)^n)).multiple c)).add (Leading.const t)
    simp only [mul_one,add_zero] at h
    exact ⟨_,h.square z⟩

theorem tested_word (k : Attractor K) (w : List Bool) (z : Point) :
    Tested K (square z ∘ word w) :=
  (((coords w 0).square k (z 0)).add ((coords w 1).square k (z 1))).add
    ((coords w 2).square k (z 2))

theorem Tested.nonzero (p : Tested K f) :
    (∃ a d, Leading K f a d ∧ d ≠ 0) ∨
    ∃ n : ℕ, n ≤ 2 ∧ ∃ a d, Leading K (f ∘ shrink n ∘ right) a d ∧ d ≠ 0 := by
  obtain ⟨d,u,pu,⟨v,hv⟩,ht⟩ := p
  by_contra! bad
  have eq (n : ℕ) (h : n ≤ 2) : u n = 0 := by
    obtain ⟨a,ha⟩ := ht n
    exact bad.2 n h a (u n) ha
  have hd := bad.1 v d hv
  rw [score,hd,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)] at pu
  simp at pu

end Critical.Cantor
