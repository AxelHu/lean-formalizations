module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


open scoped BigOperators

namespace DotExplore.Packing

/-- Integer increments of a saturated tight chain force a large coordinate.
The row and column index sets may already be the positive support. -/
theorem exists_large_weight {ι κ : Type*} (S : Finset ι) (J : Finset κ)
    (a : κ → ι → ℕ) (x : ι → ℚ) (r : ℕ)
    (hS : S.Nonempty) (hcard : S.card ≤ J.card)
    (hr : 0 < r)
    (hrow : ∀ j ∈ J, 1 ≤ ∑ i ∈ S, x i * (a j i : ℚ))
    (hcol : ∀ i ∈ S, ∑ j ∈ J, a j i ≤ r) :
    ∃ i ∈ S, 1 ≤ (r : ℚ) * x i := by
  classical
  by_contra! hsmall
  have hjn : J.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hS) hcard)
  have hrowcount : ∀ j ∈ J, r < ∑ i ∈ S, a j i := by
    intro j hj
    have hz : ∃ i ∈ S, a j i ≠ 0 := by
      by_contra! hzero
      have he : ∑ i ∈ S, x i * (a j i : ℚ) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hzero i hi]
        simp
      linarith [hrow j hj]
    obtain ⟨i, hi, hne⟩ := hz
    have hpos : 0 < (a j i : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    have hstrict : (∑ i ∈ S, ((r : ℚ) * x i) * (a j i : ℚ)) <
        ∑ i ∈ S, (a j i : ℚ) := by
      apply Finset.sum_lt_sum
      · intro i hi
        simpa using mul_le_mul_of_nonneg_right (hsmall i hi).le
          (show 0 ≤ (a j i : ℚ) by positivity)
      · exact ⟨i, hi, by simpa using mul_lt_mul_of_pos_right (hsmall i hi) hpos⟩
    simp_rw [mul_assoc, ← Finset.mul_sum] at hstrict
    have hm : (r : ℚ) ≤ (r : ℚ) * ∑ i ∈ S, x i * (a j i : ℚ) := by
      simpa using mul_le_mul_of_nonneg_left (hrow j hj)
        (show 0 ≤ (r : ℚ) by positivity)
    have ht := hm.trans_lt hstrict
    rw [← Nat.cast_sum] at ht
    exact_mod_cast ht
  have hs : (∑ j ∈ J, r) < ∑ j ∈ J, ∑ i ∈ S, a j i :=
    Finset.sum_lt_sum_of_nonempty hjn hrowcount
  rw [Finset.sum_comm] at hs
  have hs2 : (∑ i ∈ S, ∑ j ∈ J, a j i) ≤ ∑ i ∈ S, r :=
    Finset.sum_le_sum hcol
  have hs3 : (∑ i ∈ S, r) ≤ ∑ j ∈ J, r := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right r hcard
  exact (not_lt_of_ge (hs2.trans hs3)) hs

/-- Pairwise t-intersection plus a large coordinate improves the packing mass.
This is the actual weighted intersection inequality, including the diagonal. -/
theorem t_mass_bound {ι : Type*} (S : Finset ι)
    (b : ι → ι → ℕ) (x : ι → ℚ) (r t : ℕ)
    (ht : 0 < t) (htr : t ≤ r)
    (hx : ∀ i ∈ S, 0 ≤ x i)
    (hb : ∀ i ∈ S, ∀ j ∈ S, t ≤ b i j)
    (hdiag : ∀ i ∈ S, b i i = r)
    (hpack : ∀ i ∈ S, ∑ j ∈ S, x j * (b i j : ℚ) ≤ (r : ℚ))
    (hl : ∃ i ∈ S, 1 ≤ (r : ℚ) * x i) :
    ∑ i ∈ S, x i ≤ ((r : ℚ) - 1) / (t : ℚ) + 1 / (r : ℚ) := by
  classical
  obtain ⟨i, hi, hxlarge⟩ := hl
  have hrp : 0 < (r : ℚ) := by
    exact_mod_cast (show 0 < r by omega)
  have htp : 0 < (t : ℚ) := by exact_mod_cast ht
  have hrt : (t : ℚ) ≤ (r : ℚ) := by exact_mod_cast htr
  have hsum : (∑ j ∈ S.erase i, x j * (t : ℚ)) ≤
      ∑ j ∈ S.erase i, x j * (b i j : ℚ) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjS := Finset.mem_of_mem_erase hj
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb i hi j hjS) (hx j hjS)
  have hpacki := hpack i hi
  rw [← Finset.sum_erase_add S (fun j => x j * (b i j : ℚ)) hi, hdiag i hi] at hpacki
  rw [← Finset.sum_mul, ← Finset.sum_erase_add S x hi] at *
  have hA : (t : ℚ) * (∑ j ∈ S.erase i, x j + x i) +
      ((r : ℚ) - t) * x i ≤ (r : ℚ) := by linarith
  have hxi : 1 / (r : ℚ) ≤ x i := (div_le_iff₀ hrp).2 (by linarith)
  have hB := mul_le_mul_of_nonneg_left hxi (sub_nonneg.mpr hrt)
  have hC : (t : ℚ) * (∑ j ∈ S.erase i, x j + x i) ≤
      (r : ℚ) - ((r : ℚ) - t) * (1 / (r : ℚ)) := by linarith
  apply (mul_le_mul_iff_right₀ htp).1
  calc
    (t : ℚ) * (∑ j ∈ S.erase i, x j + x i) ≤
        (r : ℚ) - ((r : ℚ) - t) * (1 / (r : ℚ)) := hC
    _ = (t : ℚ) * (((r : ℚ) - 1) / (t : ℚ) + 1 / (r : ℚ)) := by
      field_simp
      ring

end DotExplore.Packing

end
