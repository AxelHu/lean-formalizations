import FiniteJump

/-! Construct a finite optimal law from every positive mean. -/

noncomputable section
namespace FlagRecovery.Hinge
open Finset

theorem roots {z w h : ℝ} (hz : 0 < z) (hw : 0 < w) (hh : 0 < h) :
    ∃ a b, 0 < a ∧ a < z ∧ z < b ∧ a*b = h ∧
      (z-a)*(b-z) = w ∧ h - a*z = value h w (z^2) := by
  let r := value h w (z^2)
  let a := (h-r)/z
  let b := (z^2+w+r)/z
  have up : z < b := by
    unfold b
    rw [lt_div_iff₀ hz]
    linarith only [hw,show 0 ≤ r from nonneg hh hw.le _]
  have aa : a*z = h-r := div_mul_cancel₀ _ hz.ne'
  have bb : b*z = z^2+w+r := div_mul_cancel₀ _ hz.ne'
  have eq : r*(r-(h-z^2-w)) = h*w := equation hh hw.le _
  have prod : a*b = h := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hz.ne')
    rw [show a*b*z^2 = a*z*(b*z) by ring,aa,bb]
    linarith only [eq]
  have fit : (z-a)*(b-z) = w := by linarith only [prod,aa,bb]
  have low : a < z :=
    sub_pos.mp (pos_of_mul_pos_left (fit.symm ▸ hw) (sub_pos.mpr up).le)
  have pos : 0 < a := pos_of_mul_pos_left (prod.symm ▸ hh) (hz.trans up).le
  exact ⟨a,b,pos,low,up,prod,fit,by change h-a*z = r; linarith only [aa]⟩

def weights (a b z x : ℝ) := if x = a then (b-z)/(b-a) else (z-a)/(b-a)

theorem two {a b z : ℝ} (az : a < z) (zb : z < b) :
    Law {a,b} (weights a b z) ∧ avg {a,b} (weights a b z) id = z ∧
       spread {a,b} (weights a b z) = (z-a)*(b-z) := by
  have ab := az.trans zb
  have pos := sub_pos.mpr ab
  have x : weights a b z a = (b-z)/(b-a) := if_pos rfl
  have y : weights a b z b = (z-a)/(b-a) := if_neg ab.ne'
  have mean : avg {a,b} (weights a b z) id = z := by
    simp only [avg,sum_pair ab.ne,x,y,id]
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,mean,?_⟩
  · intro t _
    unfold weights
    split
    · exact div_nonneg (sub_nonneg.mpr zb.le) pos.le
    exact div_nonneg (sub_nonneg.mpr az.le) pos.le
  · rw [sum_pair ab.ne,x,y,← add_div,div_eq_iff pos.ne']
    ring
  rw [spread,mean]
  simp only [avg,sum_pair ab.ne,x,y,sq]
  field_simp
  ring

theorem attain {z w h : ℝ} (hz : 0 < z) (hw : 0 ≤ w) (hh : 0 < h) :
    ∃ S p, Law S p ∧ avg S p id = z ∧ spread S p = w ∧
      payoff S p (cut h) = value h w (z^2) := by
  rcases hw.eq_or_lt with rfl|hw
  · obtain ⟨l,m,_,e⟩ := singleton z
    refine ⟨_,_,l,m,e,?_⟩
    simp only [payoff,avg,sum_singleton,one_mul,cut,sq,value,disc,
      mul_zero,add_zero,sub_zero, Real.sqrt_sq_eq_abs]
    rcases le_total h (z^2) with lo|lo
    · rw [abs_of_nonpos (sub_nonpos.mpr lo),max_eq_right (sub_nonpos.mpr lo)]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr lo),max_eq_left (sub_nonneg.mpr lo)]
    ring
  obtain ⟨a,b,ap,az,zb,prod,fit,e⟩ := roots hz hw hh
  obtain ⟨l,m,t⟩ := two az zb
  refine ⟨_,_,l,m,t.trans fit,?_⟩
  have ab := az.trans zb
  have small : a^2 ≤ h := by nlinarith only [prod,mul_le_mul_of_nonneg_left ab.le ap.le]
  have big : h ≤ b^2 := by nlinarith only [prod,mul_le_mul_of_nonneg_right ab.le (ap.trans ab).le]
  simp only [payoff,avg,sum_pair ab.ne,cut,sq,max_eq_left (sub_nonneg.mpr small),
    max_eq_right (sub_nonpos.mpr big),mul_zero,add_zero]
  rw [weights,if_pos rfl,← e,← prod]
  have pos := sub_pos.mpr ab
  field_simp

end FlagRecovery.Hinge
