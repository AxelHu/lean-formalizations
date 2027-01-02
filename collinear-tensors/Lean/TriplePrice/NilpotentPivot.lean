module
public import TriplePrice.NilpotentExp

@[expose] public section
noncomputable section

namespace TriplePrice.Residue
open Finset
variable {R : Type*} [CommRing R] {p : ℕ}

variable [Fact p.Prime] [CharP R p]

/-- A three-step pivot. The fourth vertex V need not be nilpotent. -/
theorem pivot {X U Y γ k : R} (hX : X^p=0) (hU : U^p=0) (hY : Y^p=0)
    (hk : γ*k=1) (V : R) :
    E p ((X-k*U)*V) * E p (U*(Y-k*V)) * E p (γ*(X-k*U)*(Y-k*V)) =
      E p (γ*X*Y) * E p (-k*U*V) := by
  let x := X-k*U
  let y := Y-k*V
  have hx : x^p=0 := by
    unfold x
    rw [sub_pow_char,hX,mul_pow,hU,mul_zero,sub_self]
  have h₁ : E p (x*V) * E p (γ*x*y) = E p (Y*(γ*x)) := by
    rw [show γ*x*y = x*(γ*y) by ring,combine hx]
    have he : V + γ*y = γ*Y := by
      unfold y
      rw [mul_sub,← mul_assoc,hk,one_mul]
      ring
    rw [he, show x*(γ*Y) = Y*(γ*x) by ring]
  have h₂ : E p (U*y) = E p (Y*U)*E p (-k*U*V) := by
    rw [mul_comm Y U,show -k*U*V = U*(-(k*V)) by ring, combine hU]
    unfold y
    rw [sub_eq_add_neg]
  have h₃ : E p (Y*(γ*x))*E p (Y*U) = E p (γ*X*Y) := by
    rw [combine hY]
    have he : γ*x+U=γ*X := by
      unfold x
      rw [mul_sub,← mul_assoc,hk,one_mul,sub_add_cancel]
    rw [he,mul_comm]
  change E p (x*V) * E p (U*y) * E p (γ*x*y) = _
  rw [mul_right_comm,h₁,h₂,← mul_assoc,h₃]

end TriplePrice.Residue
