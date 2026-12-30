module
public import CommutingLifts.LieProportionsLog

/-!
# Extraction of the mass of words of a prescribed total degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Series

open PowerSeries Radius

theorem linear_cost (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cost (C a * X) n = a ^ n / n := by
  rw [cost_level _ (by simp)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [sum_eq_single j]
  · simp [mul_pow, ← map_pow]
  · intro i _ h
    have hi : j+1 ≠ i+1 := by omega
    rw [mul_pow, ← map_pow, coeff_C_mul_X_pow, ite_eq_right hi, zero_div]
  · simp

def initial (u : ℕ → ℝ) (n : ℕ) : PS :=
  ∑ i : Fin n, monomial (i.val+1) (u i)

theorem initial_eq (u : ℕ → ℝ) (n : ℕ) :
    (X : PS) ^ (n+1) ∣ shifted u - initial u n := by
  apply X_pow_dvd_iff.mpr
  intro m hm
  rw [map_sub, initial, map_sum, Fin.sum_univ_eq_sum_range
    (fun i => coeff m (monomial (i+1) (u i)))]
  cases m with
  | zero => simp [coeff_monomial, coeff_zero_eq_constantCoeff_apply, shifted]
  | succ j =>
    simp only [coeff_monomial, Nat.succ_inj, shifted_succ]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega)), sub_self]

def indexSum {n k : ℕ} (w : Fin k → Fin n) := ∑ i, ((w i).val + 1)

def mass (u : ℕ → ℝ) {n k : ℕ} (w : Fin k → Fin n) := ∏ i, u (w i)

theorem coeff_words (u : ℕ → ℝ) (n k : ℕ) :
    coeff n ((shifted u) ^ k) =
      ∑ w : Fin k → Fin n, if n = indexSum w then mass u w else 0 := by
  have hd := (initial_eq u n).trans (sub_dvd_pow_sub_pow _ _ k)
  have he := X_pow_dvd_iff.mp hd n (by omega)
  rw [map_sub, sub_eq_zero] at he
  rw [he, initial, Fintype.sum_pow, map_sum]
  apply sum_congr rfl
  intro w _
  rw [prod_monomial (fun i => (w i).val + 1) (fun i => u (w i)), coeff_monomial]
  rfl

theorem mass_nn {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) {n k : ℕ} (w : Fin k → Fin n) :
    0 ≤ mass u w :=
  prod_nonneg (fun _ _ => hu _)

theorem word_upper {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (n k : ℕ) :
    coeff n ((shifted u) ^ (k+1)) / (k+1:ℝ) ≤ (∑ i ∈ range n, u i) ^ (k+1) := by
  rw [coeff_words, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro w _
  rw [← div_eq_mul_inv]
  have hw := mass_nn hu w
  split
  · exact div_le_self hw (by simp)
  · rw [zero_div]
    exact hw

theorem cost_upper {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    cost (shifted u) n ≤ ∑ k ∈ range n, (∑ i ∈ range n, u i) ^ (k+1) := by
  rw [cost_level _ (shifted_const _)]
  exact sum_le_sum fun i _ => word_upper hu n i

theorem linear_upper (a : ℝ) (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) :
    cost (C a * X) n ≤ ∑ k ∈ range n, a ^ (k+1) := by
  rw [linear_cost a hn]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine (div_le_self (pow_nonneg ha _) (by simp)).trans ?_
  exact single_le_sum (fun k _ => pow_nonneg ha (k+1)) (mem_range.mpr (by omega : j < j+1))

end Series

end LieProportions

end
end CommutingLifts
