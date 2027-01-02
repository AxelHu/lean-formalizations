module
public import TriplePrice.ExponentRead
public import TriplePrice.CyclicMoments

@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Moments
open Finset Polynomial Roots

variable {K : Type*} [Field K] {w : Profile.Value K} {y ξ a : K}
    {P : K[X]} {c t d : ℝ}

def Bound (w : Profile.Value K) (ξ y : K) (c t : ℝ) (P : K[X]) :=
  ∀ i, (scalarLevel w).ok (read y P (moment ξ i)) (t - i*c)

theorem start (w : Profile.Value K) (ξ y : K) (c : ℝ) :
    Bound w ξ y c 0 1 := by
  intro i
  rw [read_one]
  cases i with
  | zero => simpa [moment] using (scalarLevel w).one
  | succ i =>
    have he : moment ξ (i+1) 0 = 0 := by rw [moment, prod_range_succ',sub_self,mul_zero]
    rw [he]
    exact (scalarLevel w).zero _

theorem forward (y a ξ : K) (P : K[X]) (i : ℕ) :
    read y (P * (X - Polynomial.C a)) (moment ξ (i+1)) =
      (y*ξ^(i+1) - a) * read y P (moment ξ (i+1)) +
      (y*(ξ^i*q ξ (i+1))) * read y P (moment ξ i) := by
  have hm : (fun n => moment ξ (i+1) (n+1)) =
      ξ^(i+1) • moment ξ (i+1) + (ξ^i*q ξ (i+1)) • moment ξ i := by
    funext n
    exact translate ξ i n
  rw [mul_sub,map_sub,LinearMap.sub_apply,read_shift,read_const,hm,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem Bound.linear (h : Bound w ξ y c t P) (hy : (scalarLevel w).ok y 0)
    (hc : 0 ≤ c) (hξ : (scalarLevel w).ok (ξ-1) c)
    (hd : d ≤ c) (ha : (scalarLevel w).ok (y-a) d) :
    Bound w ξ y c (t+d) (P * (X - Polynomial.C a)) := by
  let H := scalarLevel w
  have hu := H.near hc hξ
  intro j
  cases j with
  | zero =>
    have h₀ : (fun n => moment ξ 0 (n+1)) = moment ξ 0 := by funext n;simp [moment]
    rw [mul_sub,map_sub,LinearMap.sub_apply,read_shift,read_const,h₀,← sub_mul]
    exact H.times ha (h 0) (by linarith)
  | succ i =>
    rw [forward]
    have h₁ : H.ok (y*ξ^(i+1)-a) d := by
      rw [show y*ξ^(i+1)-a = y*(ξ^(i+1)-1)+(y-a) by ring]
      exact H.add (H.times hy (H.near_pow hc hξ _) (by linarith)) ha
    have h₂ : H.ok (y*(ξ^i*q ξ (i+1))) 0 :=
      H.product hy (H.product (H.power_zero hu i) (H.sum fun j _ => H.power_zero hu j))
    exact H.add (H.times h₁ (h (i+1)) (by linarith))
      (H.times h₂ (h i) (by rw [Nat.cast_succ];linarith))

theorem Bound.normalize (h : Bound w ξ y c t P)
    (hn : a ≠ 0) (he : w.v a = t) :
    Bound w ξ y c 0 (P * Polynomial.C a⁻¹) := by
  intro i
  rw [read_const]
  have hh : (scalarLevel w).ok a⁻¹ (-t) := by intro _; rw [inverse w hn,he]
  exact (scalarLevel w).times hh (h i) (by linarith)

end TriplePrice.Charged.Moments
