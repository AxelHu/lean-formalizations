module
public import CommutingLifts.LieProportionsTraceWords

/-!
# A lower bound for the signed cycle sum with joint divisors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace TraceWords

theorem choose_scale (q : ℝ) (hq : 1 ≤ q) (r n : ℕ) (h : q*r ≤ n) :
    q^r ≤ (n.choose r : ℝ) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    have hp : 0 ≤ q := by linarith
    cases n with
    | zero =>
      rw [Nat.cast_zero] at h
      exfalso
      exact (not_lt_of_ge h) (mul_pos (by linarith : 0 < q) (by positivity))
    | succ n =>
      push_cast at h
      have h' := ih n (by linarith)
      have he := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq n r)
      push_cast at he
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r+1)
      rw [← he, pow_succ, mul_assoc, mul_comm (n + 1 : ℝ)]
      exact mul_le_mul h' h (by positivity) (by positivity)

theorem choose_lower {r n : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    ((n:ℝ)/r)^r ≤ (n.choose r : ℝ) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  refine choose_scale _ ?_ _ _ ?_
  · rwa [le_div_iff₀ hr', one_mul, Nat.cast_le]
  · rw [div_mul_cancel₀ _ hr'.ne']

theorem choose_upper {r n : ℕ} (hn : r ≤ n) :
    (n.choose r : ℝ) ≤ (Real.exp 1 * ((n:ℝ)/r)) ^ r := by
  have h := Real.sum_choose_le_exp_pow hn
  rw [div_mul_eq_mul_div, mul_div_assoc] at h
  refine le_trans ?_ h
  exact single_le_sum (fun i _ => Nat.cast_nonneg _) (mem_range.mpr (by omega : r < r+1))

def traceSum (p N t : ℕ) (s : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  count p N t + ∑ b ∈ s, u b * count p (N/b) (t/b)

theorem trace_lower {p n r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hn : r < n)
    (s : Finset ℕ) (hs : ∀ b ∈ s, 2 ≤ b ∧ b ∣ n ∧ b ∣ r)
    (u : ℕ → ℝ) (hu : ∀ b ∈ s, |u b| ≤ 1) :
    ((n:ℝ)/r)^r ≤ |traceSum p n r s u| := by
  have ht := (abs_le.mp (correction hp hr hn s hs u hu)).1
  have he : 2 ≤ (p:ℝ)^r := by
    have hw : 2 ≤ p^r := hp.trans (by
      simpa using Nat.pow_le_pow_right (by omega : 0 < p) hr)
    exact_mod_cast hw
  have hpos : (0:ℝ) ≤ n.choose r := by positivity
  refine (choose_lower hr hn.le).trans ((le_trans ?_ (le_abs_self _)))
  unfold traceSum
  have heq : (count p n r : ℝ) = n.choose r * (p:ℝ)^r := by simp [count]
  rw [heq] at ht ⊢
  linarith [mul_le_mul_of_nonneg_left he hpos]

theorem compare {p n r : ℕ} (hp : 2 ≤ p) (hr : 0 < r) (hn : r < n)
    (s : Finset ℕ) (hs : ∀ b ∈ s, 2 ≤ b ∧ b ∣ n ∧ b ∣ r)
    (u : ℕ → ℝ) (hu : ∀ b ∈ s, |u b| ≤ 1) :
    ((r:ℝ)/n)^(p*r-r) / (Real.exp 1 * p)^(p*r) ≤
    |traceSum p n r s u| / count p (p*n) (p*r) := by
  have hp' : 0 < p := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hn hp'
  have hc : (0:ℝ) < count p (p*n) (p*r) := by
    exact_mod_cast (show 0 < count p (p*n) (p*r) from
      lt_of_lt_of_le (by decide : 0 < 4) (four hp (Nat.mul_pos hp' hr) hm))
  have hd : (count p (p*n) (p*r) : ℝ) ≤
      (Real.exp 1 * (n/r) * p)^(p*r) := by
    have hh := choose_upper hm.le
    have hq : ((p*n : ℕ):ℝ) / (↑(p*r:ℕ):ℝ) = n/r := by
      push_cast
      field_simp
    rw [hq] at hh
    rw [count, Nat.cast_mul, Nat.cast_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have hs' := trace_lower hp hr hn s hs u hu
  rw [div_le_div_iff₀ (by positivity) hc]
  refine le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs' (by positivity))
  have hc' : r ≤ p*r := Nat.le_mul_of_pos_left r hp'
  have hn' : 0 < n := by omega
  rw [pow_sub₀ _ (by positivity : (r:ℝ) / n ≠ 0) hc']
  simp only [mul_pow, div_pow]
  exact le_of_eq (by field_simp)

end TraceWords

end LieProportions

end
end CommutingLifts
