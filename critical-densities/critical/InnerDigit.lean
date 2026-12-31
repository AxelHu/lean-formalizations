import NarrowCone

/-! The change of width on replacing one digit is almost independent
of both the preceding row and the following column. -/
noncomputable section
namespace Critical.Cantor.Walk
open Real Quad

theorem narrow_column (v : Path) :
    word v first 1 - word v 0 1 ≤ size v / 150000 ∧
    word v first 2 - word v 0 2 ≤ size v / 150000 := by
  induction v with
  | nil => norm_num [word,first]
  | cons i v ih =>
    obtain ⟨x,y,z,_,_⟩ := column (show Cone first 0 by norm_num [Cone,first]) v
    unfold size at *
    cases i <;> simp only [word,branch,Function.comp_apply,left,right,drift,
      Matrix.cons_val_zero,Matrix.cons_val_one,third]
    all_goals constructor <;> linarith only [ih.1,ih.2,x,y,z]

def minChange : ℝ := 1 + 4999994/10^12
def maxChange : ℝ := 1 + 5000830/10^12

theorem ratio_arithmetic {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (row : b+c ≤ a/2000)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (cy : y ≤ x/150000) (cz : z ≤ x/150000) :
    let l := a*(3*x/5)+b*(y/2)+c*(45*z/101)
    let inc := (5*a+b+c)*(3/5000005)*(x+5*y+5*z)
    minChange*l ≤ l+inc ∧ l+inc ≤ maxChange*l := by
  have e := mul_le_mul row (show y+z ≤ 2*x/150000 by linarith) (by positivity)
    (by positivity)
  have j := mul_le_mul (show 5*a+b+c ≤ (5+1/2000)*a by linarith)
    (show x+5*y+5*z ≤ (1+10/150000)*x by linarith) (by positivity) (by positivity)
  have k := mul_le_mul (show 5*a ≤ 5*a+b+c by linarith)
    (show x ≤ x+5*y+5*z by linarith) hx (by positivity)
  dsimp only [minChange,maxChange]
  constructor <;> linarith only [e,j,k,mul_nonneg ha hx,
    mul_nonneg hb hy,mul_nonneg hb hz,mul_nonneg hc hy,mul_nonneg hc hz]

theorem inner_change (u v : Path) :
    minChange * size (u++false::v) ≤ size (u++true::v) ∧
    size (u++true::v) ≤ maxChange * size (u++false::v) := by
  obtain ⟨b,c,pa,pb,pc,_,_,h⟩ := top_row u
  have s := narrow u
  have e : transverse u = b+c := by simp [transverse,h]
  rw [e] at s
  obtain ⟨x,y,z,_,_⟩ := column (show Cone first 0 by norm_num [Cone,first]) v
  obtain ⟨l,r⟩ := narrow_column v
  have t := ratio_arithmetic pa.le pb pc s x y z l r
  dsimp only at t
  change minChange * (word (u++false::v) first 0 - word (u++false::v) 0 0) ≤
      word (u++true::v) first 0 - word (u++true::v) 0 0 ∧
    word (u++true::v) first 0 - word (u++true::v) 0 0 ≤
      maxChange * (word (u++false::v) first 0 - word (u++false::v) 0 0)
  simp only [append,Function.comp_apply,h,word,branch,left,right,drift,
    Matrix.cons_val_zero,Matrix.cons_val_one,third]
  constructor <;> linarith only [t.1,t.2]

end Critical.Cantor.Walk
