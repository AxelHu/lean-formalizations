module
public import PrefixChoice.TwoRadii
public import Mathlib.Tactic.LinearCombination

/-!
# Removing all unwanted odd factors

The two-radius identity consumes exactly one factor of two.
An auxiliary rule for a power of two removes the odd cofactor.
-/

@[expose] public section
namespace PrefixChoice.Stencil

theorem square_tower (a : ℕ) :
    ∃ u : ℤ, Odd u ∧ (3 : ℤ)^(2^(a+1)) = 1 + 2^(a+3) * u := by
  induction a with
  | zero => exact ⟨1,odd_one,by norm_num⟩
  | succ a ih =>
    obtain ⟨u,hu,he⟩ := ih
    refine ⟨u + 2 * (2^(a+1) * u^2),hu.add_even (even_two_mul _),?_⟩
    rw [pow_succ (2 : ℕ) (a+1),pow_mul,he]
    simp only [pow_succ]
    ring

theorem cancel_odd {u : ℤ} (hu : Odd u) (k : ℕ) :
    ∃ a b : ℤ, a * u + b * 2^k = 1 := by
  obtain ⟨t,rfl⟩ := hu
  induction k with
  | zero => exact ⟨0,1,by ring⟩
  | succ k ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨a + b * 2^k, -b*t, ?_⟩
    rw [pow_succ]
    linear_combination h

theorem cancel_double {u : ℤ} (hu : Odd u) {k : ℕ} (hk : 0 < k) :
    ∃ a b : ℤ, a * (2*u) + b * 2^k = 2 := by
  obtain ⟨a,b,h⟩ := cancel_odd hu (k-1)
  refine ⟨a,b,?_⟩
  calc
    _ = a * (2*u) + b * 2^(k-1+1) := by rw [Nat.sub_add_cancel hk]
    _ = _ := by rw [pow_succ]; linear_combination 2 * h

/-- One common odd factor, independent of the coset and input. -/
theorem one_factor (a : ℕ) :
    ∃ u : ℤ, Odd u ∧ ∀ (j : Word (a+2)) (v e : Coord (a+2) → ℤ),
      stencil j 1 v e - 3^(2^(a+1)-1) * stencil j 0 v e =
        2 * u * ∏ i, e i := by
  obtain ⟨u,hu,he⟩ := square_tower a
  have h3 : Odd (3 : ℤ) := ⟨1,by norm_num⟩
  refine ⟨3^(2^(a+1)-1)*u,h3.pow.mul hu,fun j v e => ?_⟩
  apply mul_left_cancel₀ (show (2 : ℤ)^(a+2) ≠ 0 by positivity)
  have h := hamming_radii j 1 v e
  rw [show (1:ℤ)+2*1 = 3 by norm_num] at h
  rw [h,he]
  rw [show a + 3 = (a+2)+1 by rfl,pow_succ (2 : ℤ) (a+2)]
  ring

end PrefixChoice.Stencil
