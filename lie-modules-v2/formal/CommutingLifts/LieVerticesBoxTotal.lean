module
public import CommutingLifts.LieVerticesBoxSign
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Total differential and the two stages of a tensor contraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieVertices

open Finset
open scoped Classical

open Module Differential Cancellation FlagAction Matrix
namespace Box

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {w : X → ℤ} {u : Y → ℤ} {n m : ℤ} {d : Matrix X X K} {e : Matrix Y Y K}

open scoped Kronecker
local notation "I₁" => (1 : Matrix X X K)
local notation "I₂" => (1 : Matrix Y Y K)

def total (w : X → ℤ) (d : Matrix X X K) (e : Matrix Y Y K) :=
  d ⊗ₖ I₂ + sign w K ⊗ₖ e

def weight (w : X → ℤ) (u : Y → ℤ) (i : X × Y) := w i.1 + u i.2

omit [Fintype X] [Fintype Y] in
theorem step (hd : Step w d) (he : Step u e) :
    Step (weight w u) (total w d e) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change w i + u j + 1 ≠ w k + u l at h
  rw [total,Matrix.add_apply,kronecker_apply,kronecker_apply]
  have h₁ : d i k * I₂ j l = 0 := by
    by_cases eq : j = l
    · subst l; rw [hd i k (by omega),zero_mul]
    · rw [Matrix.one_apply,ite_eq_right eq,mul_zero]
  rw [h₁,zero_add]
  by_cases eq : i = k
  · subst k; rw [he j l (by omega),mul_zero]
  · rw [sign,diagonal_apply_ne _ eq,zero_mul]

theorem square (hd : Step w d) (sq : d*d = 0) (sq' : e*e = 0) :
    total w d e * total w d e = 0 := by
  unfold total
  simp only [mul_add,add_mul,← mul_kronecker_mul,mul_one,one_mul,sq,sq',
    zero_kronecker,kronecker_zero,zero_add,add_zero]
  rw [← add_kronecker,add_comm,sign_d hd,zero_kronecker]

variable {b : Matrix X X K} {c : Matrix Y Y K}

theorem closed (a : Pin w d n b) (z : Pin u e m c) :
    total w d e * (b ⊗ₖ c) = 0 := by
  rw [total,add_mul,← mul_kronecker_mul,← mul_kronecker_mul,a.closed,z.closed,
      zero_kronecker,kronecker_zero,add_zero]

theorem kills (a : Pin w d n b) (z : Pin u e m c) :
    (b ⊗ₖ c) * total w d e = 0 := by
  rw [total,mul_add,← mul_kronecker_mul,← mul_kronecker_mul,a.kills,z.kills,
      zero_kronecker,kronecker_zero,add_zero]

theorem first (h : Matrix X X K)
    (eh : h * sign w K + sign w K * h = 0) (hh : b + (d*h + h*d) = 1) :
    b ⊗ₖ I₂ + (total w d e * (h ⊗ₖ I₂) + (h ⊗ₖ I₂) * total w d e) = 1 := by
  rw [total,add_mul,mul_add,add_add_add_comm]
  simp only [← mul_kronecker_mul,one_mul,mul_one]
  rw [← add_kronecker,← add_kronecker,add_comm (sign w K * h),eh,zero_kronecker,add_zero,
    ← add_kronecker,hh,one_kronecker_one]

theorem second (a : Pin w d n b) (k : Matrix Y Y K)
    (hk : c + (e*k + k*e) = 1) :
    b ⊗ₖ c + (total w d e * ((sign w K*b) ⊗ₖ k) +
      ((sign w K*b) ⊗ₖ k) * total w d e) = b ⊗ₖ I₂ := by
  have hb : b * sign w K = sign w K * b :=
    sign_commutes (fun i j h => Classical.byContradiction (fun hn =>
      h ((a.layer i j hn).1.trans (a.layer i j hn).2.symm)))
  have hz : d*(sign w K*b) = 0 := by rw [← hb,← mul_assoc,a.closed,zero_mul]
  rw [total,add_mul,mul_add]
  simp only [← mul_kronecker_mul,hz,zero_kronecker,zero_add,
    mul_assoc (sign w K) b d,a.kills,mul_zero]
  rw [← mul_assoc,sign_sq,one_mul,mul_assoc (sign w K) b,hb,← mul_assoc,sign_sq,one_mul,
    ← kronecker_add,← kronecker_add,hk]

theorem tensor (hd : Step w d) (sd : d*d = 0) (cd : Concentrated w d n)
    (he : Step u e) (se : e*e = 0) (ce : Concentrated u e m) :
    Concentrated (weight w u) (total w d e) (n+m) := by
  obtain ⟨b,h,a,hh,eh⟩ := normalized hd sd cd
  obtain ⟨c,k,z,hk,_⟩ := normalized he se ce
  apply Pin.concentrated (b := b ⊗ₖ c)
  refine ⟨closed a z,kills a z,?_,?_⟩
  · refine ⟨((sign w K*b) ⊗ₖ k) + h ⊗ₖ I₂,?_⟩
    rw [mul_add,add_mul,add_add_add_comm,← add_assoc,second a k hk,first h eh hh]
  · rintro ⟨i,j⟩ ⟨l,r⟩ hn
    rw [kronecker_apply] at hn
    obtain ⟨i',l'⟩ := a.layer i l (left_ne_zero_of_mul hn)
    obtain ⟨j',r'⟩ := z.layer j r (right_ne_zero_of_mul hn)
    exact ⟨congrArg₂ (· + ·) i' j',congrArg₂ (· + ·) l' r'⟩

end Box

end LieVertices

end
end CommutingLifts
