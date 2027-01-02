module
public import TriplePrice.GridTerms
public import TriplePrice.FilteredMinors
public import TriplePrice.ActiveNumbers
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Absolute root levels, for the same real-valued field used in the grid

No completeness or discreteness is needed. All primitive roots of a
given order are powers of one another. Specialization at 1 then fixes
their common distance to 1.
-/
@[expose] public section
noncomputable section

namespace TriplePrice.Charged.Roots
open Finset

variable {K : Type*} [Field K] (w : Profile.Value K) {z y : K} {p n : ℕ}

theorem power (hx : z ≠ 0) (k : ℕ) : w.v (z^k) = k*w.v z := by
  induction k with
  | zero => simp [w.one]
  | succ k ih =>
    rw [pow_succ, w.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

theorem inverse (hx : z ≠ 0) : w.v z⁻¹ = -w.v z := by
  have h := w.mul (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, w.one] at h
  linarith

theorem unit (hn : 0 < n) (h : IsPrimitiveRoot z n) : w.v z = 0 := by
  have e := power w (h.ne_zero hn.ne') n
  rw [h.pow_eq_one, w.one] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hn.ne')

theorem switch (h : z ≠ y) : w.v (y-z) = w.v (z-y) := by
  rw [← neg_sub z y, w.neg (sub_ne_zero.mpr h)]

theorem power_le (hn : 1 < n) (hz : IsPrimitiveRoot z n)
    (hy : IsPrimitiveRoot y n) : w.v (1-z) ≤ w.v (1-y) := by
  have hp : 0 < n := by omega
  have : NeZero n := ⟨hp.ne'⟩
  obtain ⟨i, _, rfl⟩ := hz.eq_pow_of_pow_eq_one hy.pow_eq_one
  rw [switch w (hz.ne_one hn), switch w (hy.ne_one hn)]
  have h₀ : 0 ≤ w.v (z-1) :=
    (scalarLevel w).sub (show (scalarLevel w).ok z 0 from fun _ => (unit w hp hz).ge)
      (scalarLevel w).one (sub_ne_zero.mpr (hz.ne_one hn))
  exact (scalarLevel w).near_pow h₀ (fun _ => le_rfl) i (sub_ne_zero.mpr (hy.ne_one hn))

theorem distance [CharZero K] (hp : p.Prime) (hw : w.v p = 1)
    (h : IsPrimitiveRoot z (p^(n+1))) :
    w.v (1-z) = A p / (p : ℝ)^n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn : 1 < p^(n+1) := one_lt_pow₀ hp.one_lt (by omega)
  have e : (∏ y ∈ primitiveRoots (p^(n+1)) K, (1-y)) = (p : K) := by
    have e := Polynomial.eval_one_cyclotomic_prime_pow (R := K) (p := p) n
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h, Polynomial.eval_prod] at e
    simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using e
  have he : (↑(p^(n+1)).totient : ℝ) * w.v (1-z) = 1 := by
    have he := w.product (primitiveRoots (p^(n+1)) K) (fun y => 1-y)
      (by rw [e];exact_mod_cast hp.ne_zero)
    rw [e,hw] at he
    have he' : (∑ y ∈ primitiveRoots (p^(n+1)) K, w.v (1-y)) =
        ∑ _ ∈ primitiveRoots (p^(n+1)) K, w.v (1-z) := by
      apply sum_congr rfl
      intro b hb
      have hy := isPrimitiveRoot_of_mem_primitiveRoots hb
      exact le_antisymm (power_le w hn hy h) (power_le w hn h hy)
    rw [he', sum_const, h.card_primitiveRoots, nsmul_eq_mul] at he
    exact he.symm
  rw [Nat.totient_prime_pow hp (by omega), Nat.succ_sub_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one] at he
  rw [A, eq_div_iff (pow_ne_zero _ (p_pos hp.two_le).ne'),
    eq_div_iff (by linarith [p_real hp.two_le] : (p:ℝ)-1 ≠ 0)]
  linarith

end TriplePrice.Charged.Roots
