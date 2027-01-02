module
public import TriplePrice.MomentDiagonal

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] {ξ : K} {p i : ℕ}

def prev (x : ℕ → K) : ℕ → K
  | 0 => 0
  | i+1 => x i

/-- In the actual normalized basis every linear factor acts by a
lower bidiagonal matrix, including at a non-strict digit boundary. -/
theorem action (hp : p.Prime) (hξ : IsPrimitiveRoot ξ p)
    (y a ε : K) (P : K[X]) (hi : i < p) :
    entry ξ y ε (P*(X-Polynomial.C a)) i =
      (y*ξ^i-a)*entry ξ y ε P i + ε*y*prev (entry ξ y ε P) i := by
  cases i with
  | zero =>
    have h₀ : (fun n => moment ξ 0 (n+1)) = moment ξ 0 := by funext n;simp [moment]
    rw [prev,entry,entry,mul_sub,map_sub,LinearMap.sub_apply,read_shift,read_const,h₀,pow_zero]
    ring
  | succ i =>
    have h₀ := hξ.ne_zero hp.ne_zero
    have hq : q ξ (i+1) ≠ 0 := by
      have e : q ξ (i+1)*(ξ-1) = ξ^(i+1)-1 := geom_sum_mul ξ (i+1)
      apply left_ne_zero_of_mul (b := ξ-1)
      rw [e]
      exact sub_ne_zero.mpr (hξ.pow_ne_one_of_pos_of_lt (by omega) hi)
    have hn : moment ξ i i ≠ 0 := by
      unfold moment
      apply prod_ne_zero_iff.mpr
      intro j hj
      apply sub_ne_zero.mpr
      intro he
      have ht := congrArg (fun a => a*(ξ-1)) he
      simp only [q,geom_sum_mul, sub_left_inj] at ht
      have hji := mem_range.mp hj
      exact hji.ne' (hξ.pow_inj (by omega) (by omega) ht)
    rw [prev,entry,entry,entry,forward,diagonal,pow_succ]
    field_simp

theorem scaled_action (hp : p.Prime) (hξ : IsPrimitiveRoot ξ p)
    (y a ε u : K) (P : K[X]) (hi : i < p) :
    entry ξ y ε (P*(X-Polynomial.C a)*Polynomial.C u⁻¹) i =
      u⁻¹*((y*ξ^i-a)*entry ξ y ε P i + ε*y*prev (entry ξ y ε P) i) := by
  rw [← action hp hξ y a ε P hi,entry,entry,read_const]
  ring

end TriplePrice.Charged.Moments
