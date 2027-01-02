module
public import TriplePrice.PowerRow

@[expose] public section
noncomputable section

namespace TriplePrice.Charged
open Finset
variable {R : Type*} [CommRing R]


/-- An unnormalized Gaussian difference. Neither division by small
factorials nor division by a cyclotomic factor occurs. -/
theorem newton_difference (η X : R) (n : ℕ) :
    newton η (n+1) (η*X) - newton η (n+1) X =
      (η^(n+1)-1)*X*newton η n X := by
  have h : newton η (n+1) (η*X) = (η^n*newton η n X) * (η*X-1) := by
    unfold newton
    rw [prod_range_succ']
    simp only [pow_succ',← mul_sub,prod_mul_distrib,prod_const,card_range,pow_zero]
  rw [h]
  unfold newton
  rw [prod_range_succ (fun j => X-η^j) n,pow_succ]
  ring

variable (H : Level R) {η X : R} {a b t : ℝ}

theorem common_charge (hb : 0 ≤ b) (hη : H.ok (η-1) b) (hx : H.ok (X-1) b)
    (n : ℕ) : H.ok (newton η n X) (n*b) := by
  have hh (j : ℕ) : H.ok (X-η^j) b := by
    simpa only [sub_sub_sub_cancel_right] using H.sub hx (H.near_pow hb hη j)
  have hs := H.prod (t := range n) (f := fun j => X-η^j) (d := fun _ => b) (fun j _ => hh j)
  simpa only [newton,sum_const,card_range,nsmul_eq_mul] using hs

theorem base_charge (hb : 0 ≤ b) (hη : H.ok (η-1) b) (hx : H.ok (X-1) t)
    (ht : b ≤ t) (n : ℕ) : H.ok (newton η (n+1) X) (n*b+t) := by
  rw [newton,prod_range_succ',pow_zero]
  have hh (j : ℕ) : H.ok (X-η^(j+1)) b := by
    simpa only [sub_sub_sub_cancel_right] using
      H.sub (H.mono hx ht) (H.near_pow hb hη (j+1))
  have hs := H.prod (t := range n) (f := fun j => X-η^(j+1)) (d := fun _ => b) (fun j _ => hh j)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  exact H.mul hs hx

/-- All powers of the same unit can be used as translates. -/
theorem shift_charge (hb : 0 ≤ b) (hη : H.ok (η-1) b)
    (hx : H.ok (X-1) b) {n : ℕ} (hh : H.ok (η^(n+1)-1) a) (s : ℕ) :
    H.ok (newton η (n+1) (η^s*X) - newton η (n+1) X) (n*b+a) := by
  induction s with
  | zero => simpa using H.zero ((n:ℝ)*b+a)
  | succ s ih =>
    rw [pow_succ',mul_assoc]
    have he := H.near_one hb (H.near_pow hb hη s) hx
    have h₁ := H.times (H.mul hh (H.near hb he)) (common_charge H hb hη he n)
      (show n*b+a ≤ a+0+n*b by linarith)
    rw [← newton_difference] at h₁
    simpa only [sub_add_sub_cancel] using H.add h₁ ih

end TriplePrice.Charged
