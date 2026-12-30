module
public import CommutingLifts.LieProportionsRadius

/-!
# A uniform bound on sums along the omitted prime powers
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace LieProportions

open Finset
open scoped Classical

namespace Near

/-- A dyadic scale adapted to the ratio of total to tail degree. -/
theorem scale {q : ℝ} (hq : 1 ≤ q) :
    ∃ d : ℕ, q ≤ 2 ^ d ∧ (d : ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  have hex : ∃ d : ℕ, q ≤ 2^d := by
    refine ⟨k, hk.le.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  cases he : Nat.find hex with
  | zero =>
    have hh := Real.log_nonneg hq
    simp only [Nat.cast_zero]
    positivity
  | succ d =>
    have hu : (2:ℝ)^d < q := lt_of_not_ge fun e => by
      have hu := Nat.find_min' hex e
      omega
    have hv := Real.log_le_log (by positivity) hu.le
    rw [Real.log_pow] at hv
    have hw := (le_div_iff₀ hl).mpr hv
    push_cast
    linarith

theorem scale_exp {q : ℝ} {d : ℕ} (hq : 1 ≤ q) (hd : q ≤ 2^d) :
    (Real.exp (-1 / q)) ^ (2^d : ℕ) ≤ 1/2 := by
  have hq' : 0 < q := by linarith
  rw [← Real.exp_natCast_mul]
  push_cast
  have ht : (2:ℝ)^d * (-1 / q) ≤ -1 := by
    rw [← mul_div_assoc, div_le_iff₀ hq']
    linarith
  refine le_trans (Real.exp_le_exp.mpr ht) ?_
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem dyadic_sum {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) {d : ℕ}
    (hd : ρ ^ (2^d : ℕ) ≤ 1/2) (N : ℕ) :
    (∑ i ∈ range N, ρ ^ (2^i : ℕ)) ≤ d+1 := by
  have hsub : range N ⊆ range (d+N) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => pow_nonneg h₀ (2^i))).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · simpa using sum_le_sum (s := range d) fun i _ => pow_le_one₀ (n := 2^i) h₀ h₁
  · refine le_trans ?_ (show (∑ i ∈ range N, ((1:ℝ)/2)^(i+1)) ≤ 1 from ?_)
    · apply sum_le_sum
      intro i _
      rw [pow_add, pow_mul]
      exact (pow_le_pow_left₀ (pow_nonneg h₀ _) hd _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self)
    · have h := (summable_geometric_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).sum_le_tsum
          (range N) (fun j _ => pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      simp only [pow_succ, ← sum_mul]
      linarith

theorem gap {p a b j : ℕ} (hp : 2 ≤ p) (hj : j < p^a) (hab : a ≤ b) :
    2^(b-a) ≤ p^b - j := by
  apply Nat.le_sub_of_add_le
  have h : 2^(b-a) ≤ p^(b-a) := Nat.pow_le_pow_left hp _
  have h' : 1 ≤ p^(b-a) := Nat.pow_pos (by omega : 0 < p)
  calc
    _ ≤ p^(b-a)+j := Nat.add_le_add_right h _
    _ ≤ p^(b-a) * (j+1) := by nlinarith
    _ ≤ p^(b-a) * p^a := Nat.mul_le_mul_left _ hj
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hab]

theorem sparse_sum {ρ : ℝ} {p d : ℕ} (hp : 2 ≤ p) (h₀ : 0 ≤ ρ)
    (h₁ : ρ ≤ 1) (hd : ρ ^ (2^d : ℕ) ≤ 1/2) (N j : ℕ) :
    (∑ a ∈ range N with j < p^a, ρ ^ (p^a-j)) ≤ d+1 := by
  have he : ∃ a, j < p^a := ⟨j, Nat.lt_pow_self (by omega)⟩
  let m := Nat.find he
  have hm : j < p^m := Nat.find_spec he
  have hs (i : ℕ) (hi : i ∈ range N ∧ j < p^i) : m ≤ i := Nat.find_min' he hi.2
  refine le_trans ?_ (dyadic_sum h₀ h₁ hd N)
  apply sum_le_sum_of_injOn (fun a => a-m)
  · intro a ha b hb h
    have ha' := hs a (mem_filter.mp ha)
    have hb' := hs b (mem_filter.mp hb)
    dsimp at h
    omega
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hb).1))
  · intro a ha
    exact pow_le_pow_of_le_one h₀ h₁ (gap hp hm (hs a (mem_filter.mp ha)))
  · exact fun _ _ _ => pow_nonneg h₀ _

end Near

end LieProportions

end
end CommutingLifts
