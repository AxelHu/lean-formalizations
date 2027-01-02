module
public import TriplePrice.NewtonDifference
public import TriplePrice.DigitInterpolation

@[expose] public section
noncomputable section
namespace TriplePrice.Charged

open Finset
variable {K I : Type*} [Field K] [CharZero K] {p : ℕ}


variable (H : Level (I → K)) {η S : I → K} {a b u : ℝ}

theorem digit_shift (hp : 1 ≤ p) (hb : 0 ≤ b) (hη : H.ok (η-1) b)
    (hS : H.ok (S-1) b) (hh : H.ok (η^p-1) a)
    (hu : smallUnits H p) (X : I → Fin p) (hu₀ : 0 ≤ u) (hx : H.ok (digit X) (-u))
    (t : ℕ) :
    H.ok (newton η p (S * (η^t * charPow η X)) - newton η p S)
      ((((p-1:ℕ):ℝ)*b+a)-((p-1:ℕ):ℝ)*u) := by
  let f := fun j : Fin p => newton η p (η^(t+j.val)*S) - newton η p S
  have hf (j : Fin p) : H.ok (f j) (((p-1:ℕ):ℝ)*b+a) := by
    have he : p-1+1=p := by omega
    have hs := shift_charge H hb hη hS (n := p-1) (by rw [he]; exact hh) (t+j.val)
    rw [he] at hs
    exact hs
  have hi := interpolate H hu X hu₀ hx f hf
  have heq : newton η p (S*(η^t*charPow η X)) - newton η p S = fun i => f (X i) i := by
    unfold f newton
    funext i
    simp only [Pi.sub_apply,Finset.prod_apply,Pi.mul_apply,Pi.pow_apply,charPow,pow_add]
    simp only [mul_comm (S i)]
  rw [heq]
  exact hi

end TriplePrice.Charged
