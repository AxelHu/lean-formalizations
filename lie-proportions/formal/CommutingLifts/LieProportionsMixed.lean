module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Polynomial.Coeff
public import CommutingLifts.LieProportionsGaps

/-!
# Mixed coefficients of the polynomial cocycle identity over arbitrary fields
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Gaps

variable {R : Type*} [CommRing R]

def indices (n : ℕ) := (range (n+1)).erase 0

theorem mem_indices {n i : ℕ} : i ∈ indices n ↔ 0 < i ∧ i ≤ n := by
  rw [indices, mem_erase, mem_range]
  omega

def form (n : ℕ) (c : ℕ → R) (u v : R) :=
  ∑ j ∈ range (n+1), c j * u^j * v^(n-j)

/-- The positive part of the binomial expansion, padded with zeros. -/
theorem positive_part {m n : ℕ} (hm : m ≤ n) (u v : R) :
    (u+v)^m - v^m = ∑ i ∈ indices n, u^i * v^(m-i) * m.choose i := by
  have h : 0 ∈ range (m+1) := mem_range.mpr (by omega)
  rw [add_pow, ← add_sum_erase _ _ h, Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_left]
  refine sum_subset (erase_subset_erase 0 (range_mono (by omega))) ?_
  intro i hi hi'
  have hm' : m < i := by
    have hi₀ := (mem_indices.mp hi).1
    change i ∉ indices m at hi'
    rw [mem_indices] at hi'
    omega
  rw [Nat.choose_eq_zero_of_lt hm', Nat.cast_zero, mul_zero]

def mix (n : ℕ) (a : ℕ → ℕ → R) (u v w : R) :=
  ∑ i ∈ indices n, ∑ k ∈ indices n, (a i k * w^k) * (v^(n-(i+k)) * u^i)

def left (n : ℕ) (c : ℕ → R) (i k : ℕ) := c (n-k) * (n-k).choose i
def right (n : ℕ) (c : ℕ → R) (i k : ℕ) := c i * (n-i).choose k

theorem mix_left (n : ℕ) {c : ℕ → R} (hend : c n = 0) (u v w : R) :
    form n c (u+v) w - form n c v w = mix n (left n c) u v w := by
  rw [form, form, ← sum_sub_distrib, ← sum_range_reflect, mix, sum_comm]
  have h : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ h, Nat.add_sub_cancel, Nat.sub_zero, hend, zero_mul, zero_mul,
    zero_mul, zero_mul, sub_zero, zero_add]
  refine sum_congr rfl fun k hk => ?_
  have hkn := (mem_indices.mp hk).2
  rw [Nat.sub_sub_self hkn, ← sub_mul, ← mul_sub, positive_part (Nat.sub_le n k),
    mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [left, show n-k-i=n-(i+k) by omega]
  ring

theorem mix_right (n : ℕ) {c : ℕ → R} (hzero : c 0 = 0) (u v w : R) :
    form n c u (v+w) - form n c u v = mix n (right n c) u v w := by
  rw [form, form, ← sum_sub_distrib, mix]
  have h : 0 ∈ range (n+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ h, hzero, zero_mul, zero_mul, zero_mul, sub_zero, zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, add_comm v w, positive_part (Nat.sub_le n i), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [right, Nat.sub_sub]
  ring

open Polynomial

/-- Extract a coefficient with v = 1 and u,w formal, not scalars in a finite field. -/
theorem mix_coeff (n : ℕ) (a : ℕ → ℕ → R) {i k : ℕ}
    (hi : i ∈ indices n) (hk : k ∈ indices n) :
    ((mix n (fun i k => C (C (a i k))) X 1 (C X)).coeff i).coeff k = a i k := by
  rw [mix]
  simp only [one_pow, one_mul, ← map_pow, ← map_mul, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem i hi]
  · simp [sum_ite_eq, hk]
  · intro j _ hji
    simp [Ne.symm hji]

variable {K : Type*} [Field K] {n : ℕ} {c : ℕ → K}

theorem to_closed (h₀ : c 0 = 0) (hn : c n = 0)
    (h : Additive (form n (fun i => C (C (c i))))) : Cocycle.Closed n c := by
  have h1 := h (X : Polynomial (Polynomial K)) 1 (C X)
  have h2 : mix n (fun i k => C (C (left n c i k))) X 1 (C X) =
            mix n (fun i k => C (C (right n c i k))) X 1 (C X) := by
    simp only [left, right, map_mul, map_natCast]
    change mix n (left n (fun i => C (C (c i)))) X 1 (C X) =
      mix n (right n (fun i => C (C (c i)))) X 1 (C X)
    rw [← mix_left n (c := fun i => C (C (c i))) (by simp [hn]),
        ← mix_right n (c := fun i => C (C (c i))) (by simp [h₀])]
    linear_combination h1
  intro i j hi hij hj
  have hi' : i ∈ indices n := mem_indices.mpr (by omega)
  have hk : n-j ∈ indices n := mem_indices.mpr (by omega)
  have h3 := congrArg (fun f : Polynomial (Polynomial K) => (f.coeff i).coeff (n-j)) h2
  rw [mix_coeff n _ hi' hk, mix_coeff n _ hi' hk, left, right, Nat.sub_sub_self hj.le,
      ← Nat.choose_symm (show n-j ≤ n-i by omega), show n-i-(n-j)=j-i by omega] at h3
  exact h3

theorem of_closed (h₀ : c 0 = 0) (hn : c n = 0)
    (h : Cocycle.Closed n c) (φ : K →+* R) : Additive (form n (φ ∘ c)) := by
  intro u v w
  have e : mix n (left n (φ ∘ c)) u v w = mix n (right n (φ ∘ c)) u v w := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
    suffices left n (φ ∘ c) i k = right n (φ ∘ c) i k by rw [this]
    obtain ⟨a,b⟩ := mem_indices.mp hi
    obtain ⟨d,e⟩ := mem_indices.mp hk
    simp only [left, right, Function.comp_apply]
    by_cases hle : i ≤ n-k
    · have hh := congrArg φ (h i (n-k) a hle (by omega))
      rw [show n-k-i=n-i-k by omega, Nat.choose_symm (show k ≤ n-i by omega),
        map_mul, map_mul, map_natCast, map_natCast] at hh
      exact hh
    · rw [Nat.choose_eq_zero_of_lt (show n-k < i by omega),
        Nat.choose_eq_zero_of_lt (show n-i < k by omega)]
      simp
  rw [← mix_left n (by simp [hn]), ← mix_right n (by simp [h₀])] at e
  linear_combination e

end Gaps

end LieProportions

end
end CommutingLifts
