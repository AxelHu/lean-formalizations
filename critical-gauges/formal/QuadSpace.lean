import QuadTest
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Sequences

/-! Quadratic pullbacks, the nine-dimensional space modulo constants. -/

noncomputable section
namespace Critical.Cantor.Quad

theorem eval_zero (p : Coeff) : eval p 0 = 0 := by simp [eval]

theorem eval_sub (p q : Coeff) (x : Point) :
    eval (p-q) x = eval p x - eval q x := by
  simp only [eval,Pi.sub_apply]
  ring

theorem eval_smul (p : Coeff) (c : ℝ) (x : Point) :
    eval (c • p) x = c * eval p x := by
  simp only [eval,Pi.smul_apply,smul_eq_mul]
  ring

def Rep (g : Point → ℝ) : Prop := ∃ p : Coeff, ∃ t : ℝ, g = fun x => eval p x + t

variable {g h : Point → ℝ}

theorem Rep.const (t : ℝ) : Rep (fun _ => t) :=
  ⟨0,t,by funext x; simp [eval]⟩

theorem Rep.add (a : Rep g) (b : Rep h) : Rep (fun x => g x + h x) := by
  obtain ⟨p,s,rfl⟩ := a
  obtain ⟨q,t,rfl⟩ := b
  refine ⟨p+q,s+t,?_⟩
  funext x
  simp only [eval,Pi.add_apply]
  ring

theorem Rep.multiple (a : Rep g) (c : ℝ) : Rep (fun x => c * g x) := by
  obtain ⟨p,s,rfl⟩ := a
  refine ⟨c • p,c*s,?_⟩
  funext x
  rw [eval_smul,mul_add]

theorem linear (a : PositiveRow g) : Rep g := by
  obtain ⟨u,v,w,t,_,_,_,_,rfl⟩ := a
  refine ⟨![u,v,w,0,0,0,0,0,0],t,?_⟩
  funext x
  change _ = (u*x 0+v*x 1+w*x 2) +
    (0*(x 0*x 0)+0*(x 1*x 1)+0*(x 2*x 2)) +
    (0*(x 0*x 1)+0*(x 0*x 2)+0*(x 1*x 2))+t
  unfold row
  ring

theorem product (a : PositiveRow g) (b : PositiveRow h) : Rep (fun x => g x * h x) := by
  obtain ⟨u,v,w,t,_,_,_,_,rfl⟩ := a
  obtain ⟨d,e,f,s,_,_,_,_,rfl⟩ := b
  refine ⟨![u*s+d*t,v*s+e*t,w*s+f*t,u*d,v*e,w*f,u*e+v*d,u*f+w*d,v*f+w*e],t*s,?_⟩
  funext x
  change _ = ((u*s+d*t)*x 0+(v*s+e*t)*x 1+(w*s+f*t)*x 2)+
    (u*d*(x 0*x 0)+v*e*(x 1*x 1)+w*f*(x 2*x 2))+
    ((u*e+v*d)*(x 0*x 1)+(u*f+w*d)*(x 0*x 2)+(v*f+w*e)*(x 1*x 2))+t*s
  unfold row
  ring

theorem post (w : List Bool) (p : Coeff) : Rep (eval p ∘ word w) := by
  have a := coords w 0
  have b := coords w 1
  have c := coords w 2
  have f := (((linear a).multiple (p 0)).add
    ((linear b).multiple (p 1))).add ((linear c).multiple (p 2))
  have d := (((product a a).multiple (p 3)).add
    ((product b b).multiple (p 4))).add ((product c c).multiple (p 5))
  have u := (((product a b).multiple (p 6)).add
    ((product a c).multiple (p 7))).add ((product b c).multiple (p 8))
  exact (f.add d).add u

theorem Rep.precompose (a : Rep g) (w : List Bool) : Rep (g ∘ word w) := by
  obtain ⟨p,s,rfl⟩ := a
  exact (post w p).add (.const s)

theorem squared (z : Point) : Rep (square z) := by
  refine ⟨![-2*z 0,-2*z 1,-2*z 2,1,1,1,0,0,0],(z 0)^2+(z 1)^2+(z 2)^2,?_⟩
  funext x
  change _ = (-2*z 0*x 0 + -2*z 1*x 1 + -2*z 2*x 2) +
    (1*(x 0*x 0) + 1*(x 1*x 1) + 1*(x 2*x 2)) +
    (0*(x 0*x 1) + 0*(x 0*x 2) + 0*(x 1*x 2)) + _
  unfold square
  ring

theorem onto (i : Bool) : Function.Surjective (branch i) := by
  intro x
  cases i
  · refine ⟨![(5/3)*x 0,2*x 1,(101/45)*x 2],?_⟩
    ext j
    fin_cases j <;> norm_num [branch,left] <;> ring_nf
    rfl
  · let a := (5/3)*(x 0-1)
    let b := 2*(x 1-1)
    let c := (101/45)*(x 2-1)
    let t := r*(a+5*b+5*c)/(1+r*(25/3+10+101/9))
    refine ⟨![a-(25/3)*t,b-2*t,c-(101/45)*t],?_⟩
    ext j
    fin_cases j <;> norm_num [branch,right,drift,t,r,a,b,c] <;> ring_nf
    rfl

theorem eq_zero_of_const {p : Coeff} (h : ∀ x, eval p x = 0) : p = 0 := by
  have a := h ![1,0,0]
  have b := h ![-1,0,0]
  have c := h ![0,1,0]
  have d := h ![0,-1,0]
  have e := h ![0,0,1]
  have f := h ![0,0,-1]
  have g₀ := h ![1,1,0]
  have g₁ := h ![1,0,1]
  have g₂ := h ![0,1,1]
  norm_num [eval] at a b c d e f g₀ g₁ g₂
  funext i
  fin_cases i <;> change p _ = 0 <;> linarith!

theorem child {p : Coeff} (hp : p ≠ 0) (i : Bool) :
    ∃ q : Coeff, ∃ t : ℝ, q ≠ 0 ∧ ∀ x, eval p (branch i x) = eval q x + t := by
  obtain ⟨q,t,h⟩ := post [i] p
  have form (x : Point) : eval p (branch i x) = eval q x + t := congrFun h x
  refine ⟨q,t,?_,form⟩
  rintro rfl
  apply hp
  apply eq_zero_of_const
  have fixed (x : Point) : eval p x = t := by
    obtain ⟨y,rfl⟩ := onto i x
    simpa [eval] using form y
  intro x
  exact (fixed x).trans ((fixed 0).symm.trans (eval_zero p))

end Critical.Cantor.Quad
