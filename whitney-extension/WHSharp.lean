import WHDescendant

noncomputable section
open Filter Finset Set Topology
namespace MixedWhitney

namespace Weight

/-- All the quotients through k are one. The remaining reciprocals
    form a geometric tail of mass k-1. -/
theorem sharp_witness (k : ℕ) (hk : 1 < k) :
    ∃ w : Weight, (∀ i < k, w.u i = 1) ∧ w.R (k-1) = k := by
  let r : ℝ := ((k:ℝ)-1)/k
  have hk' : (1:ℝ) < k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hr : 0 < r := div_pos (by linarith) hk0
  have hr1 : r < 1 := (div_lt_one hk0).mpr (by linarith)
  let u : ℕ → ℝ := fun j => (1 / r)^(j+1-k)
  have hu (j : ℕ) : 0 < u j := by unfold u; positivity
  have hm : Monotone u := fun i j hij =>
    pow_le_pow_right₀ ((le_div_iff₀ hr).mpr (by linarith)) (by omega)
  have he : (fun j => 1 / u (j+(k-1))) = fun j => r^j := by
    funext j
    unfold u
    rw [show j+(k-1)+1-k = j from by omega, one_div, one_div, inv_pow, inv_inv]
  have hs : HasSum (fun j => 1 / u (j+(k-1))) k := by
    rw [he]
    have hid : (1-r)⁻¹ = (k:ℝ) := by
      unfold r
      rw [← one_div]
      apply (div_eq_iff (by linarith [show ((k:ℝ)-1)/k < 1 from hr1] :
        1 - ((k:ℝ)-1)/k ≠ 0)).mpr
      field_simp
      ring
    exact hid ▸ hasSum_geometric_of_lt_one hr.le hr1
  have ha : Summable fun j => 1 / u j := (summable_nat_add_iff (k-1)).mp hs.summable
  refine ⟨⟨u,hu,hm,ha⟩, ?_, hs.tsum_eq⟩
  intro i hi
  change u i = 1
  simp [u, Nat.sub_eq_zero_of_le hi]

theorem sharp_comparison (k : ℕ) (hk : 1 < k) :
    ∃ w : Weight, w.L k = 1 ∧ w.S k = k.factorial / (2*k:ℝ)^k := by
  obtain ⟨w,hu,hr⟩ := sharp_witness k hk
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hz : w.level k = 1 := by rw [level, hr, div_self hp.ne']
  have ht : ∀ i < k, w.tau i = 2*k := by
    intro i hi
    refine Nat.decreasingInduction' (P := fun j => w.tau j = 2*k) ?_
      (show i ≤ k-1 by omega) ?_
    · intro j hj _ ih
      unfold tau at *
      rw [hu j (by omega), w.R_decomp j, hu j (by omega)]
      rw [hu (j+1) (by omega), Nat.cast_succ] at ih
      linarith
    · change w.tau (k-1) = 2*k
      rw [tau, hu (k-1) (by omega), hr, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
  refine ⟨w, ?_, ?_⟩
  · rw [L_product, capProduct, hz]
    exact prod_eq_one fun i hi => by rw [hu i (mem_range.mp hi), min_self]
  · calc
      w.S k = ∏ i ∈ range k, ((i:ℝ)+1) / (2*k:ℝ) := by
        refine prod_congr rfl fun i hi => ?_
        rw [descQuot, ht _ (mem_range.mp hi)]
      _ = _ := by
        rw [prod_div_distrib, prod_const, card_range,
          Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
        simp

end Weight

end MixedWhitney
