import EMResidue
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Orthogonality of the grid shifts -/

noncomputable section
open Finset
open scoped Classical

namespace Empirical

open scoped ComplexConjugate
variable {Q : ℕ} {ζ : ℂ}

theorem unit_conj (h : IsPrimitiveRoot ζ Q) (hq : 0 < Q) (j : ℕ) :
    ζ^j * conj (ζ^j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, h.norm'_eq_one hq.ne']
  simp

theorem cancel_character (h : IsPrimitiveRoot ζ Q) (hq : 0 < Q)
    {i j : ℕ} (hne : ¬ i ≡ j [MOD Q]) :
    (∑ k ∈ range Q, (ζ^i * conj (ζ^j))^k) = 0 := by
  have hp : (ζ^i * conj (ζ^j))^Q = 1 := by
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul,
      h.pow_eq_one]
    simp
  have hd : ζ^i * conj (ζ^j) ≠ 1 := by
    intro he
    have he' : ζ^i = ζ^j := by
      calc
        _ = ζ^i * (ζ^j * conj (ζ^j)) := by rw [unit_conj h hq, mul_one]
        _ = ζ^j * (ζ^i * conj (ζ^j)) := mul_left_comm _ _ _
        _ = ζ^j := by rw [he,mul_one]
    have hsub : ∀ a b : ℕ, a ≤ b → ζ^a = ζ^b → a ≡ b [MOD Q] := by
      intro a b hab hab'
      apply (Nat.modEq_iff_dvd' hab).mpr
      apply h.dvd_of_pow_eq_one
      apply mul_left_cancel₀ (pow_ne_zero a (h.ne_zero hq.ne'))
      rw [← pow_add,Nat.add_sub_of_le hab,mul_one,hab']
    exact hne ((le_total i j).elim (fun e => hsub i j e he')
      (fun e => (hsub j i e he'.symm).symm))
  refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hd)
  rw [geom_sum_mul, hp, sub_self]

theorem pair_sum (h : IsPrimitiveRoot ζ Q) (hq : 0 < Q)
    {i j : ℕ} {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖∑ k ∈ range Q, (x*(ζ^i)^k) * conj (y*(ζ^j)^k)‖ ≤
      if i ≡ j [MOD Q] then (Q:ℝ) else 0 := by
  split
  · refine (norm_sum_le _ _).trans ?_
    have hxy := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    calc
      _ ≤ ∑ _k ∈ range Q, (1:ℝ) := by
        refine sum_le_sum (fun k _ => ?_)
        simpa only [norm_mul,Complex.norm_conj,norm_pow,h.norm'_eq_one hq.ne',one_pow,
          mul_one] using hxy
      _ = _ := by simp
  · rename_i hn
    have eq : (∑ k ∈ range Q, (x*(ζ^i)^k)*conj (y*(ζ^j)^k)) =
        x*conj y*(∑ k ∈ range Q, (ζ^i * conj (ζ^j))^k) := by
      rw [mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [map_mul,map_pow,mul_pow]
      ring
    rw [eq,cancel_character h hq hn,mul_zero,norm_zero]

end Empirical
