module
public import WeightBlocks.SparseChoice

/-!
# Rounding the pool and all replacement samples at once
-/

@[expose] public section
namespace WeightBlocks.Reduce
noncomputable section
open Finset

variable {C I : Type*} [Fintype C] [Fintype I]
variable {x : C → ℝ} {b : C → ℕ}

theorem ceiling_loss {J : ℕ} (hx : Inside b x)
    (hj : 0 < J) (hc : (free b x).card ≤ J) :
    ((∑ i, ⌈x i⌉₊ : ℕ):ℝ) - ∑ i, x i < J := by
  classical
  let f (i : C) := (⌈x i⌉₊ : ℝ) - x i
  have hzero (i : C) (_ : i ∈ @univ C _) (hi : i ∉ free b x) : f i = 0 := by
    have hl := hx i
    have hor : x i = 0 ∨ x i = b i := by
      by_cases ha : x i = 0
      · exact Or.inl ha
      exact Or.inr (le_antisymm hl.2 (le_of_not_gt fun h =>
        hi (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne hl.1 (Ne.symm ha), h⟩)))
    rcases hor with h|h <;> simp [f,h]
  rw [Nat.cast_sum, ← sum_sub_distrib]
  change ∑ i, f i < J
  rw [← sum_subset (subset_univ _) hzero]
  rcases (free b x).eq_empty_or_nonempty with he|hn
  · simpa only [he, sum_empty] using (show (0:ℝ) < J by exact_mod_cast hj)
  have hh := sum_lt_sum_of_nonempty hn
    (fun i _ => (show f i < 1 by
      unfold f
      linarith only [Nat.ceil_lt_add_one (hx i).1]))
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans_le (Nat.cast_le.mpr hc)

theorem round_up {N : ℕ} (A : C → I → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hx : Inside b x) (hj : 0 < Fintype.card I)
    (hprice : (∑ i, x i) + (Fintype.card I : ℝ) ≤ N + 1) :
    ∃ z : C → ℕ, (∀ i, z i ≤ b i) ∧ ∑ i, z i ≤ N ∧
      ∀ j, (∑ i, x i * A i j) ≤ ∑ i, (z i:ℝ) * A i j := by
  obtain ⟨y,hy,hs,hc,hf⟩ := sparse A hx
  refine ⟨fun i => ⌈y i⌉₊, fun i => Nat.ceil_le.mpr (hy i).2, ?_, ?_⟩
  · have hl := ceiling_loss hy hj hf
    have hb : ((∑ i, ⌈y i⌉₊ : ℕ):ℝ) < ((N+1:ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hl,hprice,hc]
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp hb)
  · intro j
    rw [← hs j]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.le_ceil (y i)) (hA i j)

end
end WeightBlocks.Reduce
