import FWEnvelope

noncomputable section
open Polynomial
namespace FiniteWhitney

/-- If the demand site is near the center, even the smallest surviving
central distance yields a gain. Deletions are charged only once. -/
theorem central_price {a y r : ℝ} {R D W : Multiset ℝ} {j : ℕ}
    (hy : |y-a| ≤ r) (hr : r ≤ 1) (hf : ∀ z ∈ R, r ≤ |a-z|)
    (he : D + W = Multiset.replicate j a + R) (hj : D.card < j) :
    allDist y W ≤ 2^(j+R.card) * (r * allDist a R) := by
  have hr₀ := (abs_nonneg (y-a)).trans hy
  have hc := congrArg Multiset.card he
  simp only [Multiset.card_add,Multiset.card_replicate] at hc
  rcases hr₀.eq_or_lt with hr₀ | hpos
  · subst r
    have hy' := sub_eq_zero.mp (abs_nonpos_iff.mp hy)
    subst y
    have hm : a ∈ W := by
      have hh := congrArg (Multiset.count a) he
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, if_pos rfl] at hh
      have hD := Multiset.count_le_card a D
      exact Multiset.count_pos.mp (by omega)
    obtain ⟨W',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp
  have h := raised_after_delete hy he
  rw [raised_replicate a hr₀, raised_actual hf] at h
  apply le_of_mul_le_mul_left _ (pow_pos hpos D.card)
  refine h.trans ?_
  calc
    _ ≤ (2:ℝ)^(j+R.card) * (r^(D.card+1) * allDist a R) := by
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr₀ hr hj) (allDist_nonneg _ _))
        (mul_nonneg (pow_nonneg hr₀ _) (allDist_nonneg _ _)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end FiniteWhitney
