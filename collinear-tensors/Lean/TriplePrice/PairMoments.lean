module
public import TriplePrice.RightInputs

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] {w : Profile.Value K} {ξ y x : K}
    {p : ℕ} [NeZero p] {P Q : K[X]} {c d : ℝ}

/-- The unperturbed two-variable right endpoint. Both exponents are
tested on the physical digit, not on arbitrary functions of monomials. -/
def pair (p : ℕ) [NeZero p] (P Q : K[X]) (y x : K) :
    ((Fin p × Fin p) → K) →ₗ[K] K where
  toFun f := read y P fun n => read x Q fun j => f (Fin.ofNat p n,Fin.ofNat p j)
  map_add' f g := by
    simp only [Pi.add_apply, ← map_add]
    apply congrArg (read y P)
    funext i
    rw [Pi.add_apply,← map_add]
    rfl
  map_smul' a f := by
    simp only [Pi.smul_apply,RingHom.id_apply, ← map_smul]
    apply congrArg (read y P)
    funext i
    rw [Pi.smul_apply,← map_smul]
    rfl

theorem pair_formula (P Q : K[X]) (y x : K) (f : Fin p × Fin p → K) :
    pair p P Q y x f =
      ∑ n ∈ P.support, ∑ j ∈ Q.support,
        P.coeff n*y^n*(Q.coeff j*x^j)*f (Fin.ofNat p n,Fin.ofNat p j) := by
  change read y P (fun n => read x Q (fun j => f (Fin.ofNat p n,Fin.ofNat p j))) = _
  simp only [formula,mul_sum,mul_assoc]

theorem on_moments (h : ξ^p = 1) (hn : ξ ≠ 1)
    (P Q : K[X]) (y x : K) (l j : ℕ) :
    let θ := coefficients (Fin p × Fin p) K ξ
    pair p P Q y x (qfall θ Prod.fst l*qfall θ Prod.snd j) =
      read y P (moment ξ l)*read x Q (moment ξ j) := by
  intro θ
  let f := qfall θ Prod.fst l*qfall θ Prod.snd j
  have hv (n k : ℕ) : f (Fin.ofNat p n,Fin.ofNat p k) = moment ξ l n * moment ξ j k := by
    exact congrArg₂ (·*·) (at_digit h hn Prod.fst l n (Fin.ofNat p n,Fin.ofNat p k) (Fin.val_ofNat p n))
      (at_digit h hn Prod.snd j k (Fin.ofNat p n,Fin.ofNat p k) (Fin.val_ofNat p k))
  change read y P (fun n => read x Q (fun k => f (Fin.ofNat p n,Fin.ofNat p k))) = _
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  apply congrArg (read y P)
  funext n
  have he : (fun k : ℕ => f (Fin.ofNat p n,Fin.ofNat p k)) = moment ξ l n • moment ξ j := funext (hv n)
  rw [he, map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem pair_bound (h : ξ^p = 1) (hn : ξ ≠ 1) (hp : Bound w ξ y c 0 P)
    (hq : Bound w ξ x d 0 Q) (l j : ℕ) :
    let θ := coefficients (Fin p × Fin p) K ξ
    (scalarLevel w).ok (pair p P Q y x (qfall θ Prod.fst l*qfall θ Prod.snd j))
      (-(l*c+j*d)) := by
  dsimp only
  rw [on_moments h hn]
  exact (scalarLevel w).times (hp l) (hq j) (by linarith)

end TriplePrice.Charged.Moments
